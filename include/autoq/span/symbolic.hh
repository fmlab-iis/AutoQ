#ifndef AUTOQ_SPAN_SYMBOLIC_HH
#define AUTOQ_SPAN_SYMBOLIC_HH

#include <cctype>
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
// for every run v of A. For each run v the equations M(x) c = w(x) are reduced
// exactly over the polynomial ring. A pivot is used only if it is proved nonzero
// under the current constraint; an entry is dropped only if it is proved zero.
// If an entry is neither, the constraint is split into (entry != 0) and
// (entry = 0) and both branches must be consistent. A residual that is not
// provably zero means some valuation satisfying the constraint leaves the span,
// so the answer is NotIncluded. Variables that occur only in B are not supported
// (UnsupportedInput); an SMT solver answer of unknown gives ResourceLimit.
//
// Constraint strings are a sequence of SMT terms that are implicitly conjoined
// (automaton union appends them, so "true" may be repeated). They are normalized
// to a single term before use.
//
// Fast paths without SMT: D_B = true makes the implication trivial. While the
// constraint is exactly true every valuation is allowed, so a nonzero constant is
// nonzero, and a nonconstant polynomial without constant term is zero at the
// origin and nonzero elsewhere. The fast paths are disabled as soon as the
// constraint is anything else (after a case split or if the user wrote one), so
// they cannot disagree with the full check, e.g. on an unsatisfiable constraint.
// Satisfiability answers are memoized by query text. smt_calls() counts the
// solver calls actually made since reset_smt_calls(), which also clears the memo.
// All queries share one Z3 context (creating a context dominated the run time);
// each query uses a fresh solver, so queries do not affect each other.
namespace AUTOQ::Span::Sym {
using SAut = AUTOQ::SymbolicAutomata;
using SState = SAut::State;
using Poly = AUTOQ::Complex::SymbolicComplex;

enum class Sign { Zero, NonZero, Mixed };

inline std::size_t& smt_calls() {
    static std::size_t count = 0;
    return count;
}
inline std::map<std::string, bool>& sat_memo() {
    static std::map<std::string, bool> memo;
    return memo;
}
inline void reset_smt_calls() {
    smt_calls() = 0;
    sat_memo().clear();
}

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
struct SmtUnknown {};

inline z3::context& z3_context() {
    static z3::context context;
    return context;
}

inline bool is_true_atom(const std::string& t) {
    if (t.empty() || t.size() % 4 != 0) return false;
    for (std::size_t k = 0; k < t.size(); k += 4)
        if (t.compare(k, 4, "true") != 0) return false;
    return true;
}

// Splits the string into top-level SMT terms, drops the atom true (possibly
// repeated, as produced by concatenating the constraints of two automata), and
// returns one term: true, the single remaining term, or their conjunction.
inline std::string normalized_constraints(const std::string& s) {
    std::vector<std::string> terms;
    const std::size_t n = s.size();
    std::size_t i = 0;
    while (i < n) {
        if (std::isspace(static_cast<unsigned char>(s[i]))) { ++i; continue; }
        std::size_t j = i;
        if (s[i] == '(') {
            int depth = 0;
            do {
                if (s[j] == '(') ++depth;
                else if (s[j] == ')') --depth;
                ++j;
            } while (j < n && depth > 0);
            if (depth != 0) throw std::invalid_argument("Unbalanced parentheses in constraints");
        } else {
            while (j < n && !std::isspace(static_cast<unsigned char>(s[j])) && s[j] != '(' && s[j] != ')') ++j;
            if (j == i) throw std::invalid_argument("Unbalanced parentheses in constraints");
        }
        std::string term = s.substr(i, j - i);
        if (!is_true_atom(term)) terms.push_back(std::move(term));
        i = j;
    }
    if (terms.empty()) return "true";
    if (terms.size() == 1) return terms.front();
    std::string result = "(and";
    for (const auto& t : terms) result += " " + t;
    return result + ")";
}

inline std::string trimmed_constraints(const SAut& a) {
    return normalized_constraints(a.constraints);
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
    const std::string key = declared + assertion;
    auto& memo = sat_memo();
    const auto found = memo.find(key);
    if (found != memo.end()) return found->second;
    ++smt_calls();
    z3::solver s(z3_context());
    s.from_string((declared + "(assert " + assertion + ")").c_str());
    const auto r = s.check();
    if (r == z3::unsat) { memo[key] = false; return false; }
    if (r == z3::sat) { memo[key] = true; return true; }
    throw SmtUnknown{};
}

inline std::string nonzero_clause(const Poly& p) {
    return "(or (distinct " + p.realToSMT() + " 0.0) (distinct " + p.imagToSMT() + " 0.0))";
}
inline std::string zero_clause(const Poly& p) {
    return "(and (= " + p.realToSMT() + " 0.0) (= " + p.imagToSMT() + " 0.0))";
}

// Facts about polynomials under a constraint D.
class Oracle {
    std::string constraints_;
    std::set<std::string> vars_;
    bool trivial_;
    mutable std::map<std::string, Sign> cache_;
public:
    explicit Oracle(const SAut& source)
        : constraints_(trimmed_constraints(source)),
          vars_(constraint_vars(source, constraints_)),
          trivial_(constraints_ == "true") {}

    Oracle strengthened(const std::string& clause, const Poly& p) const {
        Oracle o = *this;
        o.constraints_ = "(and " + constraints_ + " " + clause + ")";
        for (const auto& v : p.vars()) o.vars_.insert(v);
        o.trivial_ = false;
        o.cache_.clear();
        return o;
    }

    Sign sign(const Poly& p) const {
        if (p.empty()) return Sign::Zero;
        if (trivial_) {
            bool any_nonzero = false;
            for (const auto& kv : p)
                if (!kv.second.isZero()) any_nonzero = true;
            if (!any_nonzero) return Sign::Zero;
            if (p.isConst()) return Sign::NonZero;
            if (p.find(AUTOQ::Complex::Term()) == p.end()) return Sign::Mixed;
        }
        const std::string key = p.realToSMT() + "|" + p.imagToSMT();
        const auto found = cache_.find(key);
        if (found != cache_.end()) return found->second;
        std::set<std::string> vars = vars_;
        for (const auto& v : p.vars()) vars.insert(v);
        const std::string head = declarations(vars);
        Sign result;
        if (!sat(head, "(and " + constraints_ + " " + nonzero_clause(p) + ")"))
            result = Sign::Zero;
        else if (sat(head, "(and " + constraints_ + " " + zero_clause(p) + ")"))
            result = Sign::Mixed;
        else
            result = Sign::NonZero;
        cache_[key] = result;
        return result;
    }

    // True iff the current constraint implies the constraints of target.
    bool implies(const SAut& target) const {
        const std::string d_b = trimmed_constraints(target);
        if (d_b == "true") return true;
        std::set<std::string> vars = vars_;
        for (const auto& v : constraint_vars(target, d_b)) vars.insert(v);
        return !sat(declarations(vars), "(and " + constraints_ + " (not " + d_b + "))");
    }
};

// Exact row reduction of [M | w] over the polynomial ring, guarded by the oracle.
class System {
    Oracle oracle_;
    std::size_t variables_;
    std::vector<std::pair<std::size_t, std::vector<Poly>>> pivots_;
public:
    enum class Status { Absorbed, Inconsistent, NeedsSplit };
    System(Oracle oracle, std::size_t variables) : oracle_(std::move(oracle)), variables_(variables) {}

    // Reduces row in place. Absorbed: the row is a new pivot or redundant.
    // Inconsistent: some valuation satisfying the constraint has no solution.
    // NeedsSplit: row[column] (returned in split) is neither provably zero nor
    // provably nonzero; the caller must split on it.
    Status add(std::vector<Poly>& row, Poly& split, std::size_t& column) {
        if (row.size() != variables_ + 1)
            throw std::invalid_argument("Wrong augmented row width");
        for (const auto& [col, pivot] : pivots_) {
            const Poly factor = row[col];
            if (factor.empty()) continue;
            const Poly scale = pivot[col];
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
                    pivots_.emplace_back(j, row);
                    return Status::Absorbed;
                case Sign::Mixed:
                    split = row[j];
                    column = j;
                    return Status::NeedsSplit;
            }
        }
        return oracle_.sign(row.back()) == Sign::Zero ? Status::Absorbed : Status::Inconsistent;
    }
    void push_pivot(std::size_t column, std::vector<Poly> row) {
        pivots_.emplace_back(column, std::move(row));
    }
    System strengthened(const std::string& clause, const Poly& p) const {
        System s(*this);
        s.oracle_ = oracle_.strengthened(clause, p);
        return s;
    }
};

// True iff for every valuation satisfying the constraint, all rows are consistent.
inline bool all_consistent(const std::vector<std::vector<Poly>>& rows, std::size_t from, System sys) {
    for (std::size_t i = from; i < rows.size(); ++i) {
        std::vector<Poly> row = rows[i];
        Poly split;
        std::size_t column = 0;
        switch (sys.add(row, split, column)) {
            case System::Status::Absorbed: continue;
            case System::Status::Inconsistent: return false;
            case System::Status::NeedsSplit: {
                System nonzero = sys.strengthened(nonzero_clause(split), split);
                nonzero.push_pivot(column, row);
                if (!all_consistent(rows, i + 1, std::move(nonzero))) return false;
                return all_consistent(rows, i, sys.strengthened(zero_clause(split), split));
            }
        }
    }
    return true;
}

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
    std::vector<std::vector<Poly>> rows;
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
                rows.push_back(std::move(equation));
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
    return all_consistent(rows, 0, System(oracle, basis.size()));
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
        std::vector<CompressedRun> basis;
        result.outcome = Outcome::Included;
        impl::enumerate(b, bi, options.qubits, options.limits, result.stats,
            result.stats.b_runs, [&](const CompressedRun& run) {
                if (options.limits.basis && basis.size() >= options.limits.basis)
                    throw AUTOQ::Span::detail::BudgetExceeded{};
                basis.push_back(run);
                result.stats.basis = basis.size();
                return true;
            });
        impl::enumerate(a, ai, options.qubits, options.limits, result.stats,
            result.stats.a_runs, [&](const CompressedRun& run) {
                if (impl::member(run, basis, oracle, options.limits, result.stats)) return true;
                result.outcome = Outcome::NotIncluded;
                result.message = "Some valuation satisfying the constraints leaves the span";
                return false;
            });
    } catch (const AUTOQ::Span::detail::BudgetExceeded&) {
        result.outcome = Outcome::ResourceLimit;
        result.message = "Search resource limit exceeded; no inclusion conclusion";
    } catch (const impl::SmtUnknown&) {
        result.outcome = Outcome::ResourceLimit;
        result.message = "The SMT solver returned unknown; no inclusion conclusion";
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
