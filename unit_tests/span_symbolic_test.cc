#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE SpanSymbolic
#include <boost/test/unit_test.hpp>
#include "autoq/span/symbolic.hh"

BOOST_AUTO_TEST_CASE(header_compiles) {
    AUTOQ::SymbolicAutomata a, b;
    a.qubitNum = b.qubitNum = 0;
    AUTOQ::Span::Options o;
    o.qubits = 0;
    const auto r = AUTOQ::Span::Sym::check_inclusion(a, b, o);
    BOOST_CHECK(r.outcome != AUTOQ::Span::Outcome::NotIncluded);
}
