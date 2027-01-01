#ifndef AUTOQ_SPAN_INCLUSION_HH
#define AUTOQ_SPAN_INCLUSION_HH

#include <algorithm>
#include <cstddef>
#include <functional>
#include <limits>
#include <map>
#include <optional>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include "autoq/aut_description.hh"

namespace AUTOQ::Span {
using Aut = AUTOQ::ConcreteAutomata;
using State = Aut::State;
using Scalar = AUTOQ::Complex::Complex;

enum class Outcome { Included, NotIncluded, ResourceLimit, UnsupportedInput };
struct Limits {
    std::size_t runs = 0;
    std::size_t basis = 0;
    std::size_t tuples = 0;
    std::size_t equations = 0;
    std::size_t search_steps = 1000000;
    std::size_t depth = 512;
};
struct Options {
    int qubits = -1;
    Limits limits{};
    bool reduce_b_basis = false;
};
struct Stats {
    // Legacy name: basis counts retained generators, not rank unless reduced.
    std::size_t a_runs = 0, b_runs = 0, basis = 0;
    std::size_t tuples = 0, equations = 0, search_steps = 0;
};
struct Transition {
    Aut::SymbolTag label;
    Aut::StateVector children;
};
struct CompressedRun {
    std::vector<std::map<State, Transition>> gamma;
    State root() const {
        if (gamma.empty() || gamma.front().size() != 1)
            throw std::invalid_argument("Invalid compressed root layer");
        return gamma.front().begin()->first;
    }
};
struct Result {
    Outcome outcome = Outcome::UnsupportedInput;
    Stats stats{};
    std::optional<CompressedRun> witness{};
    std::string message{};
};
inline const char* to_string(Outcome o) {
    switch (o) {
        case Outcome::Included: return "Included";
        case Outcome::NotIncluded: return "NotIncluded";
        case Outcome::ResourceLimit: return "ResourceLimit";
        case Outcome::UnsupportedInput: return "UnsupportedInput";
    }
    return "UnsupportedInput";
}
namespace detail {
struct BudgetExceeded {};
inline void tick(std::size_t& count, std::size_t limit) {
    if (count == std::numeric_limits<std::size_t>::max() ||
        (limit != 0 && count >= limit)) throw BudgetExceeded{};
    ++count;
}
inline bool exact_backend() {
#if defined(COMPLEX_nTuple)
    return AUTOQ::Complex::nTuple::N == 4;
#elif defined(COMPLEX_FiveTuple)
    return true;
#elif defined(COMPLEX_RadicalTuple)
    return true;
#else
    return false;
#endif
}

// Over a faithfully represented subring of C, nonzero multiplication is
// invertible over C. No coefficient division or floating-point test is used.
// A row holds the coefficients of the unknowns followed by one or more
// right-hand sides, so that several systems with the same left-hand side share
// one elimination.
template<class C> class LinearSystem {
    std::size_t variables_;
    std::size_t rhs_;
    std::map<std::size_t, std::vector<C>> pivots_{};
    bool consistent_ = true;
    std::size_t failed_ = 0;
public:
    explicit LinearSystem(std::size_t variables, std::size_t rhs = 1) : variables_(variables), rhs_(rhs) {}
    bool add(std::vector<C> row) {
        const std::size_t width = variables_ + rhs_;
        if (row.size() != width)
            throw std::invalid_argument("Wrong augmented row width");
        if (!consistent_) return false;
        for (const auto& [column, pivot] : pivots_) {
            const C factor = row[column];
            if (factor.isZero()) continue;
            const C scale = pivot[column];
            for (std::size_t j = 0; j < width; ++j) {
                C value = scale * row[j] - factor * pivot[j];
                value.fraction_simplification();
                row[j] = std::move(value);
            }
        }
        for (std::size_t j = 0; j < variables_; ++j) {
            if (!row[j].isZero()) {
                pivots_.emplace(j, std::move(row));
                return true;
            }
        }
        for (std::size_t j = variables_; j < width; ++j) {
            if (!row[j].isZero()) {
                consistent_ = false;
                failed_ = j - variables_;
                break;
            }
        }
        return consistent_;
    }
    // After add() returned false: a right-hand side that has no solution.
    std::size_t failed() const { return failed_; }
    // Every pivot row is zero before its pivot, so the rows are in echelon form
    // and a column is a pivot iff it is independent of the columns before it.
    bool is_pivot(std::size_t column) const { return pivots_.count(column) != 0; }
};
using Index = std::map<State, std::vector<Transition>>;
inline Index index_automaton(const Aut& aut) {
    Index index;
    std::map<State, Aut::Tag> used;
    for (const auto& [label, parents] : aut.transitions) {
        for (const auto& [parent, alternatives] : parents) {
            for (const auto& children : alternatives) {
                if (children.size() != (label.is_internal() ? 2U : 0U))
                    throw std::invalid_argument("Invalid transition arity");
                if (!label.tag()) continue;
                if ((used[parent] & label.tag()) != 0)
                    throw std::invalid_argument("Overlapping choices for one top state");
                used[parent] |= label.tag();
                if (label.is_internal() && label.symbol().qubit() <= 0)
                    throw std::invalid_argument("Explicit positive qubit labels required");
                index[parent].push_back({label, children});
            }
        }
    }
    return index;
}

// Enumerates the ordered perfect depth-n slice. Transitions ending at other
// depths or carrying a different qubit index cannot generate this slice.
template<class Visitor> void enumerate(
    const Aut& aut, const Index& index, int n, const Limits& limits,
    Stats& stats, std::size_t& run_count, Visitor&& visitor) {
    CompressedRun run;
    run.gamma.resize(static_cast<std::size_t>(n) + 1);
    bool stopped = false;
    std::function<void(int, const std::set<State>&)> layer;
    layer = [&](int d, const std::set<State>& states) {
        if (stopped) return;
        tick(stats.search_steps, limits.search_steps);
        std::vector<State> ordered(states.begin(), states.end());
        std::vector<std::vector<const Transition*>> choices;
        for (State q : ordered) {
            std::vector<const Transition*> candidates;
            auto found = index.find(q);
            if (found != index.end()) {
                for (const auto& t : found->second) {
                    if ((d == n && t.label.is_leaf()) ||
                        (d < n && t.label.is_internal() &&
                         t.label.symbol().qubit() == d + 1))
                        candidates.push_back(&t);
                }
            }
            if (candidates.empty()) return;
            choices.push_back(std::move(candidates));
        }
        std::map<State, Transition> selected;
        std::function<void(std::size_t, Aut::Tag)> pick;
        pick = [&](std::size_t i, Aut::Tag common) {
            if (stopped) return;
            tick(stats.search_steps, limits.search_steps);
            if (i == ordered.size()) {
                run.gamma[static_cast<std::size_t>(d)] = selected;
                if (d == n) {
                    tick(run_count, limits.runs);
                    stopped = !visitor(run);
                } else {
                    std::set<State> next;
                    for (const auto& [q, t] : selected) {
                        (void)q;
                        next.insert(t.children.begin(), t.children.end());
                    }
                    layer(d + 1, next);
                }
                return;
            }
            for (const Transition* t : choices[i]) {
                const auto mask = common & t->label.tag();
                if (!mask) continue;
                selected.insert_or_assign(ordered[i], *t);
                pick(i + 1, mask);
                if (stopped) return;
            }
            selected.erase(ordered[i]);
        };
        pick(0, std::numeric_limits<Aut::Tag>::max());
    };
    for (State root : aut.finalStates) {
        layer(0, {root});
        if (stopped) break;
    }
}

// Visits the distinct coordinates of the given runs together and passes the row
// of their amplitudes (in the order of runs) to on_row until it returns false.
template<class OnRow> bool each_row(const std::vector<const CompressedRun*>& runs,
                                    const Limits& limits, Stats& stats, OnRow&& on_row) {
    if (runs.empty()) return true;
    const auto layers = runs.front()->gamma.size();
    if (!layers) throw std::invalid_argument("Empty compressed run");
    using Tuple = std::vector<State>;
    Tuple roots;
    for (const auto* r : runs) {
        if (r->gamma.size() != layers)
            throw std::invalid_argument("Mismatched compressed depths");
        roots.push_back(r->root());
    }
    std::set<Tuple> frontier{roots};
    for (std::size_t d = 0; d < layers; ++d) {
        std::set<Tuple> next;
        for (const auto& tuple : frontier) {
            tick(stats.tuples, limits.tuples);
            if (d + 1 == layers) {
                std::vector<Scalar> row;
                row.reserve(runs.size());
                for (std::size_t j = 0; j < runs.size(); ++j) {
                    const auto& t = runs[j]->gamma[d].at(tuple[j]);
                    if (!t.label.is_leaf() || !t.children.empty())
                        throw std::invalid_argument("Invalid compressed leaf");
                    row.push_back(t.label.symbol().complex);
                }
                tick(stats.equations, limits.equations);
                if (!on_row(std::move(row))) return false;
            } else {
                for (std::size_t side = 0; side < 2; ++side) {
                    Tuple child;
                    child.reserve(runs.size());
                    for (std::size_t j = 0; j < runs.size(); ++j) {
                        const auto& t = runs[j]->gamma[d].at(tuple[j]);
                        if (!t.label.is_internal() || t.children.size() != 2)
                            throw std::invalid_argument("Invalid compressed internal node");
                        child.push_back(t.children[side]);
                    }
                    // Limit frontier memory before allocating additional tuples.
                    if (!next.count(child) && limits.tuples && next.size() >= limits.tuples)
                        throw BudgetExceeded{};
                    next.insert(std::move(child));
                }
            }
        }
        frontier = std::move(next);
    }
    return true;
}

// Checks all targets against one basis with a single elimination. Returns the
// index of a target outside the span, or nothing if all of them are inside.
inline std::optional<std::size_t> first_nonmember(const std::vector<CompressedRun>& targets,
                                                  const std::vector<CompressedRun>& basis,
                                                  const Limits& limits, Stats& stats) {
    if (targets.empty()) return std::nullopt;
    std::vector<const CompressedRun*> runs;
    for (const auto& b : basis) runs.push_back(&b);
    for (const auto& t : targets) runs.push_back(&t);
    LinearSystem<Scalar> solver(basis.size(), targets.size());
    if (each_row(runs, limits, stats, [&](std::vector<Scalar> row) { return solver.add(std::move(row)); }))
        return std::nullopt;
    return solver.failed();
}

inline bool member(const CompressedRun& target, const std::vector<CompressedRun>& basis,
                   const Limits& limits, Stats& stats) {
    return !first_nonmember({target}, basis, limits, stats).has_value();
}

// Appends to basis (which must be independent) every candidate that is not in
// the span of basis and the candidates before it, with a single elimination.
inline void extend_basis(std::vector<CompressedRun>& basis, std::vector<CompressedRun>& candidates,
                         const Limits& limits, Stats& stats) {
    std::vector<const CompressedRun*> runs;
    for (const auto& b : basis) runs.push_back(&b);
    for (const auto& c : candidates) runs.push_back(&c);
    LinearSystem<Scalar> solver(runs.size(), 0);
    each_row(runs, limits, stats, [&](std::vector<Scalar> row) { return solver.add(std::move(row)); });
    const std::size_t old = basis.size();
    for (std::size_t j = 0; j < candidates.size(); ++j)
        if (solver.is_pivot(old + j)) basis.push_back(std::move(candidates[j]));
    candidates.clear();
}

// Runs handled by one elimination. Growing with the basis keeps the repeated
// work on the basis amortized, and the bound keeps the table from growing with
// the number of all runs.
inline std::size_t batch_size(std::size_t basis) { return std::max<std::size_t>(256, basis); }
} // namespace detail

inline Result check_inclusion(const Aut& a, const Aut& b, Options options) {
    Result result;
    if (!detail::exact_backend()) {
        result.message = "Requires FiveTuple, nTuple with N=4, or RadicalTuple";
        return result;
    }
    if (options.qubits < 0) {
        result.message = "Negative qubit depth";
        return result;
    }
    if (options.limits.depth &&
        static_cast<std::size_t>(options.qubits) > options.limits.depth) {
        result.outcome = Outcome::ResourceLimit;
        result.message = "Depth limit exceeded";
        return result;
    }
    try {
        const auto ai = detail::index_automaton(a);
        const auto bi = detail::index_automaton(b);
        std::vector<CompressedRun> basis;
        result.outcome = Outcome::Included;
        detail::enumerate(b, bi, options.qubits, options.limits, result.stats,
            result.stats.b_runs, [&](const CompressedRun& run) {
                if (!options.reduce_b_basis ||
                    !detail::member(run, basis, options.limits, result.stats)) {
                    if (options.limits.basis && basis.size() >= options.limits.basis)
                        throw detail::BudgetExceeded{};
                    basis.push_back(run);
                    result.stats.basis = basis.size();
                }
                return true;
            });
        std::vector<CompressedRun> batch;
        const auto flush = [&]() {
            const auto bad = detail::first_nonmember(batch, basis, options.limits, result.stats);
            if (bad) {
                result.witness = batch[*bad];
                result.outcome = Outcome::NotIncluded;
            }
            batch.clear();
            return !bad;
        };
        bool inside = true;
        try {
            detail::enumerate(a, ai, options.qubits, options.limits, result.stats,
                result.stats.a_runs, [&](const CompressedRun& run) {
                    batch.push_back(run);
                    if (batch.size() >= detail::batch_size(basis.size())) inside = flush();
                    return inside;
                });
        } catch (const detail::BudgetExceeded&) {
            // The runs found before the limit can still refute the inclusion.
            if (flush()) throw;
            inside = false;
        }
        if (inside) flush();
    } catch (const detail::BudgetExceeded&) {
        result.outcome = Outcome::ResourceLimit;
        result.witness.reset();
        result.message = "Search resource limit exceeded; no inclusion conclusion";
    } catch (const std::invalid_argument& e) {
        result.outcome = Outcome::UnsupportedInput;
        result.witness.reset();
        result.message = e.what();
    }
    return result;
}
} // namespace AUTOQ::Span
#endif
