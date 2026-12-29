#ifndef AUTOQ_SPAN_SYMBOLIC_HH
#define AUTOQ_SPAN_SYMBOLIC_HH

#include <cstddef>
#include <functional>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include "z3/z3++.h"
#include "autoq/aut_description.hh"
#include "autoq/span/inclusion.hh"

// Span inclusion for SymbolicAutomata. Amplitude variables are shared by name
// between the two automata. Let D_A and D_B be their constraints. The check is
//   for all x: D_A(x) => D_B(x) and v(x) in span{ g(x) : g a run of B }
// for every run v of A. The linear system M(x) c = w(x) is solved by exact
// elimination over the polynomial ring: a pivot is used only if an SMT query
// proves it is nonzero on D_A, and an entry is dropped only if D_A proves it
// is zero. A residual that is not provably zero on D_A means some valuation in
// D_A leaves the span, so the answer is NotIncluded. If no entry of a column is
// provably zero or nonzero the check would need a case split, which is not
// supported; the result is UnsupportedInput. Variables that occur only in B are
// not supported either.
namespace AUTOQ::Span::Sym {
using SAut = AUTOQ::SymbolicAutomata;
using SState = SAut::State;
using Poly = AUTOQ::Complex::SymbolicComplex;

enum class Sign { Zero, NonZero, Mixed };

struct Transition {
    SAut::SymbolTag label;
    SAut::StateVector children;
};
struct CompressedRun {
    std::vector<std::map<SState, Transition>> gamma;
    SState root() const {
        if (gamma.empty() || gamma.front().size() != 1)
            throw std::invalid_argument("Invalid compressed root layer");
        return gamma.front().begin()->first;
    }
};

namespace impl {
inline std::string trimmed_constraints(const SAut& a) {
    const auto begin = a.constraints.find_first_not_of(" \t\r\n");
    if (begin == std::string::npos) return "true";
    const auto end = a.constraints.find_last_not_of(" \t\r\n");
    return a.constraints.substr(begin, end - begin + 1);
}

inline std::set<std::string> constraint_vars(const SAut& a, const std::string& constraints) {
    std::set<std::string> result;
    for (const auto& v : a.vars)
        if (constraints.find(v) != std::string::npos) result.insert(v);
    return result;
}

inline std::string declarations(const std::set<std::string>& vars) {
    std::string s = "(declare-const sqrt2 Real)\n(assert (>= sqrt2 0))\n(assert (= (* sqrt2 sqrt2) 2))\n";
    for (const auto& v : vars) s += "(declare-const " + v + " Real)\n";
    return s;
}

inline bool sat(const std::string& declared, const std::string& assertion) {
    z3::context c;
    z3::solver s(c);
    s.from_string((declared + "(assert " + assertion + ")").c_str());
    const auto r = s.check();
    if (r == z3::sat) return true;
    if (r == z3::unsat) return false;
    throw std::invalid_argument("The SMT solver returned unknown");
}

// Facts about polynomials under the constraint D of the source automaton.
class Oracle {
    std::string constraints_;
    std::set<std::string> vars_;
    mutable std::map<std::string, Sign> cache_;
public:
    explicit Oracle(const SAut& source)
        : constraints_(trimmed_constraints(source)),
          vars_(constraint_vars(source, constraints_)) {}
    const std::string& constraints() const { return constraints_; }
    const std::set<std::string>& vars() const { return vars_; }

    Sign sign(const Poly& p) const {
        if (p.empty()) return Sign::Zero;
        const std::string re = p.realToSMT();
        const std::string im = p.imagToSMT();
        const std::string key = re + "|" + im;
        const auto found = cache_.find(key);
        if (found != cache_.end()) return found->second;
        std::set<std::string> vars = vars_;
        for (const auto& v : p.vars()) vars.insert(v);
        const std::string head = declarations(vars);
        Sign result;
        if (!sat(head, "(and " + constraints_ + " (or (distinct " + re + " 0.0) (distinct " + im + " 0.0)))"))
            result = Sign::Zero;
        else if (sat(head, "(and " + constraints_ + " (= " + re + " 0.0) (= " + im + " 0.0))"))
            result = Sign::Mixed;
        else
            result = Sign::NonZero;
        cache_[key] = result;
        return result;
    }

    // True iff D_source implies the constraints of target.
    bool implies(const SAut& target) const {
        const std::string d_b = trimmed_constraints(target);
        std::set<std::string> vars = vars_;
        for (const auto& v : constraint_vars(target, d_b)) vars.insert(v);
        return !sat(declarations(vars), "(and " + constraints_ + " (not " + d_b + "))");
    }
};

// Exact row reduction of [M | w] over the polynomial ring, guarded by the oracle.
class System {
    const Oracle& oracle_;
    std::size_t variables_;
    std::vector<std::pair<std::size_t, std::vector<Poly>>> pivots_;
    bool consistent_ = true;
public:
    System(const Oracle& oracle, std::size_t variables) : oracle_(oracle), variables_(variables) {}
    // Returns false iff the system is inconsistent for some valuation satisfying D.
    bool add(std::vector<Poly> row) {
        if (row.size() != variables_ + 1)
            throw std::invalid_argument("Wrong augmented row width");
        if (!consistent_) return false;
        for (const auto& [column, pivot] : pivots_) {
            const Poly factor = row[column];
            if (factor.empty()) continue;
            const Poly scale = pivot[column];
            for (std::size_t j = 0; j <= variables_; ++j) {
                Poly value = scale * row[j] - factor * pivot[j];
                value.fraction_simplification();
                row[j] = std::move(value);
            }
        }
        for (std::size_t j = 0; j < variables_; ++j) {
            if (row[j].empty()) continue;
            switch (oracle_.sign(row[j])) {
                case Sign::Zero: continue;
                case Sign::NonZero:
                    pivots_.emplace_back(j, std::move(row));
                    return true;
                case Sign::Mixed:
                    throw std::invalid_argument("Symbolic inclusion needs a case split on a pivot");
            }
        }
        if (oracle_.sign(row.back()) == Sign::Zero) return true;
        consistent_ = false;
        return false;
    }
};

using Index = std::map<SState, std::vector<Transition>>;
inline Index index_automaton(const SAut& aut) {
    Index index;
    std::map<SState, SAut::Tag> used;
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

template<class Visitor> void enumerate(
    const SAut& aut, const Index& index, int n, const Limits& limits,
    Stats& stats, std::size_t& run_count, Visitor&& visitor) {
    CompressedRun run;
    run.gamma.resize(static_cast<std::size_t>(n) + 1);
    bool stopped = false;
    std::function<void(int, const std::set<SState>&)> layer;
    layer = [&](int d, const std::set<SState>& states) {
        if (stopped) return;
        AUTOQ::Span::detail::tick(stats.search_steps, limits.search_steps);
        std::vector<SState> ordered(states.begin(), states.end());
        std::vector<std::vector<const Transition*>> choices;
        for (SState q : ordered) {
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
        std::map<SState, Transition> selected;
        std::function<void(std::size_t, SAut::Tag)> pick;
        pick = [&](std::size_t i, SAut::Tag common) {
            if (stopped) return;
            AUTOQ::Span::detail::tick(stats.search_steps, limits.search_steps);
            if (i == ordered.size()) {
                run.gamma[static_cast<std::size_t>(d)] = selected;
                if (d == n) {
                    AUTOQ::Span::detail::tick(run_count, limits.runs);
                    stopped = !visitor(run);
                } else {
                    std::set<SState> next;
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
        pick(0, std::numeric_limits<SAut::Tag>::max());
    };
    for (SState root : aut.finalStates) {
        layer(0, {root});
        if (stopped) break;
    }
}

inline bool member(const CompressedRun& target, const std::vector<CompressedRun>& basis,
                   const Oracle& oracle, const Limits& limits, Stats& stats) {
    const auto layers = target.gamma.size();
    if (!layers) throw std::invalid_argument("Empty compressed run");
    std::vector<const CompressedRun*> runs{&target};
    for (const auto& b : basis) {
        if (b.gamma.size() != layers)
            throw std::invalid_argument("Mismatched compressed depths");
        runs.push_back(&b);
    }
    using Tuple = std::vector<SState>;
    Tuple roots;
    for (const auto* r : runs) roots.push_back(r->root());
    std::set<Tuple> frontier{roots};
    System solver(oracle, basis.size());
    for (std::size_t d = 0; d < layers; ++d) {
        std::set<Tuple> next;
        for (const auto& tuple : frontier) {
            AUTOQ::Span::detail::tick(stats.tuples, limits.tuples);
            if (d + 1 == layers) {
                std::vector<Poly> equation;
                for (std::size_t j = 1; j < runs.size(); ++j) {
                    const auto& t = runs[j]->gamma[d].at(tuple[j]);
                    if (!t.label.is_leaf() || !t.children.empty())
                        throw std::invalid_argument("Invalid compressed leaf");
                    equation.push_back(t.label.symbol().complex);
                }
                const auto& t = target.gamma[d].at(tuple[0]);
                if (!t.label.is_leaf() || !t.children.empty())
                    throw std::invalid_argument("Invalid compressed target leaf");
                equation.push_back(t.label.symbol().complex);
                AUTOQ::Span::detail::tick(stats.equations, limits.equations);
                if (!solver.add(std::move(equation))) return false;
            } else {
                for (std::size_t side = 0; side < 2; ++side) {
                    Tuple child;
                    for (std::size_t j = 0; j < runs.size(); ++j) {
                        const auto& t = runs[j]->gamma[d].at(tuple[j]);
                        if (!t.label.is_internal() || t.children.size() != 2)
                            throw std::invalid_argument("Invalid compressed internal node");
                        child.push_back(t.children[side]);
                    }
                    if (!next.count(child) && limits.tuples && next.size() >= limits.tuples)
                        throw AUTOQ::Span::detail::BudgetExceeded{};
                    next.insert(std::move(child));
                }
            }
        }
        frontier = std::move(next);
    }
    return true;
}

inline void collect_leaf_vars(const Index& index, std::set<std::string>& out) {
    for (const auto& [state, transitions] : index) {
        (void)state;
        for (const auto& t : transitions)
            if (t.label.is_leaf())
                for (const auto& v : t.label.symbol().complex.vars()) out.insert(v);
    }
}
} // namespace impl

inline Result check_inclusion(const SAut& a, const SAut& b, Options options) {
    Result result;
    if (!AUTOQ::Span::detail::exact_backend()) {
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
        const auto ai = impl::index_automaton(a);
        const auto bi = impl::index_automaton(b);
        std::set<std::string> a_vars = a.vars, b_vars;
        impl::collect_leaf_vars(ai, a_vars);
        impl::collect_leaf_vars(bi, b_vars);
        for (const auto& v : b_vars)
            if (!a_vars.count(v))
                throw std::invalid_argument("Variable " + v + " occurs only in the target automaton");
        const impl::Oracle oracle(a);
        if (!oracle.implies(b)) {
            result.outcome = Outcome::NotIncluded;
            result.message = "The constraints of the source do not imply the constraints of the target";
            return result;
        }
        std::vector<impl::CompressedRun> basis;
        result.outcome = Outcome::Included;
        impl::enumerate(b, bi, options.qubits, options.limits, result.stats,
            result.stats.b_runs, [&](const impl::CompressedRun& run) {
                if (options.limits.basis && basis.size() >= options.limits.basis)
                    throw AUTOQ::Span::detail::BudgetExceeded{};
                basis.push_back(run);
                result.stats.basis = basis.size();
                return true;
            });
        impl::enumerate(a, ai, options.qubits, options.limits, result.stats,
            result.stats.a_runs, [&](const impl::CompressedRun& run) {
                if (impl::member(run, basis, oracle, options.limits, result.stats)) return true;
                result.outcome = Outcome::NotIncluded;
                result.message = "Some valuation satisfying the constraints leaves the span";
                return false;
            });
    } catch (const AUTOQ::Span::detail::BudgetExceeded&) {
        result.outcome = Outcome::ResourceLimit;
        result.message = "Search resource limit exceeded; no inclusion conclusion";
    } catch (const std::invalid_argument& e) {
        result.outcome = Outcome::UnsupportedInput;
        result.message = e.what();
    } catch (const z3::exception& e) {
        result.outcome = Outcome::UnsupportedInput;
        result.message = std::string("SMT error: ") + e.msg();
    }
    return result;
}
} // namespace AUTOQ::Span::Sym
#endif
