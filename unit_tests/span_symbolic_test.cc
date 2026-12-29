#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE SpanSymbolic
#include <boost/test/unit_test.hpp>
#include <set>
#include <string>
#include <vector>
#include "autoq/span/symbolic.hh"

namespace {
using SA = AUTOQ::SymbolicAutomata;
using P = AUTOQ::Complex::SymbolicComplex;
using AUTOQ::Span::Outcome;

P var(const std::string& name) { return P::MySymbolicComplexConstructor(name); }
P num(int v) { return P::MySymbolicComplexConstructor(v); }

// One qubit; each generator is a pair of amplitudes (value of |0>, value of |1>).
SA make(const std::vector<std::pair<P, P>>& generators, const std::string& constraints,
        const std::set<std::string>& vars) {
    SA a;
    a.qubitNum = 1;
    a.vars = vars;
    a.constraints = constraints;
    SA::State next = 0;
    for (const auto& g : generators) {
        const SA::State root = next++, left = next++, right = next++;
        a.finalStates.push_back(root);
        a.transitions[SA::SymbolTag(AUTOQ::Symbol::Symbolic(1), 1)][root].insert(SA::StateVector{left, right});
        a.transitions[SA::SymbolTag(AUTOQ::Symbol::Symbolic(g.first), 1)][left].insert(SA::StateVector{});
        a.transitions[SA::SymbolTag(AUTOQ::Symbol::Symbolic(g.second), 1)][right].insert(SA::StateVector{});
    }
    a.stateNum = next;
    return a;
}

Outcome run(const SA& a, const SA& b) {
    AUTOQ::Span::Options o;
    o.qubits = 1;
    return AUTOQ::Span::Sym::check_inclusion(a, b, o).outcome;
}

const std::set<std::string> AB{"aR", "aI", "bR", "bI"};
}

BOOST_AUTO_TEST_CASE(header_compiles) {
    SA a, b;
    a.qubitNum = b.qubitNum = 0;
    AUTOQ::Span::Options o;
    o.qubits = 0;
    const auto r = AUTOQ::Span::Sym::check_inclusion(a, b, o);
    BOOST_CHECK(r.outcome != Outcome::NotIncluded);
}

// The remaining cases need an exact backend (FiveTuple, nTuple N=4 or RadicalTuple).
#define REQUIRE_EXACT_BACKEND() \
    if (!AUTOQ::Span::detail::exact_backend()) { BOOST_TEST_MESSAGE("skipped: no exact backend"); return; }

// (a,b) is in the span of itself for every valuation, including a=b=0; this needs a case split.
BOOST_AUTO_TEST_CASE(self_inclusion_with_free_variables) {
    REQUIRE_EXACT_BACKEND();
    const auto s = make({{var("a"), var("b")}}, "true", AB);
    BOOST_CHECK(run(s, s) == Outcome::Included);
}

// a=1, b=0 gives (1,0), which is not a multiple of (0,1).
BOOST_AUTO_TEST_CASE(swapped_amplitudes_are_not_included) {
    REQUIRE_EXACT_BACKEND();
    const auto a = make({{var("a"), var("b")}}, "true", AB);
    const auto b = make({{var("b"), var("a")}}, "true", AB);
    BOOST_CHECK(run(a, b) == Outcome::NotIncluded);
}

// With constraints true and constant pivots, no SMT query is needed.
BOOST_AUTO_TEST_CASE(inside_standard_basis_without_smt) {
    REQUIRE_EXACT_BACKEND();
    const auto a = make({{var("a"), var("b")}}, "true", AB);
    const auto basis = make({{num(1), num(0)}, {num(0), num(1)}}, "true", {});
    AUTOQ::Span::Sym::reset_smt_calls();
    BOOST_CHECK(run(a, basis) == Outcome::Included);
    BOOST_CHECK_EQUAL(AUTOQ::Span::Sym::smt_calls(), 0U);
}

// b = 0 is forced by the constraint of the source, so (a,b) lies in span{(1,0)}.
BOOST_AUTO_TEST_CASE(constraint_makes_inclusion_hold) {
    REQUIRE_EXACT_BACKEND();
    const auto line = make({{num(1), num(0)}}, "true", {});
    const auto free = make({{var("a"), var("b")}}, "true", AB);
    BOOST_CHECK(run(free, line) == Outcome::NotIncluded);
    const auto forced = make({{var("a"), var("b")}}, "(and (= bR 0.0) (= bI 0.0))", AB);
    BOOST_CHECK(run(forced, line) == Outcome::Included);
}

// The source constraint must imply the target constraint.
BOOST_AUTO_TEST_CASE(constraint_implication_is_required) {
    REQUIRE_EXACT_BACKEND();
    const auto a = make({{var("a"), var("b")}}, "true", AB);
    const auto b = make({{var("a"), var("b")}}, "(= aR 0.0)", AB);
    BOOST_CHECK(run(a, b) == Outcome::NotIncluded);
    BOOST_CHECK(run(b, a) == Outcome::Included);
}

BOOST_AUTO_TEST_CASE(variable_only_in_target_is_unsupported) {
    REQUIRE_EXACT_BACKEND();
    const auto a = make({{num(1), num(0)}}, "true", {});
    const auto b = make({{var("c"), num(0)}}, "true", {"cR", "cI"});
    BOOST_CHECK(run(a, b) == Outcome::UnsupportedInput);
}
