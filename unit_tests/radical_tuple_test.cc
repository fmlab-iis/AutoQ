/*****************************************************************************
 *  AUTOQ Tree Automata Library
 *
 *  Description:
 *    Arithmetic test suite for AUTOQ::Complex::RadicalTuple (exact amplitudes
 *    sum q * sqrt(d) * zeta^j).  Every identity is checked exactly (canonical
 *    form) and, where applicable, numerically against std::complex<double>.
 *
 *****************************************************************************/

#include <cmath>
#include <complex>
#include <random>
#include <string>
#include <vector>

#include "autoq/complex/radicaltuple.hh"

#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE RadicalTuple
#include <boost/test/unit_test.hpp>

using AUTOQ::Complex::RadicalTuple;
using Rat = RadicalTuple::Rat;
using Int = RadicalTuple::Int;

namespace {

// RadicalTuple::N is a static; always restore it so test order does not matter.
struct NGuard {
    long long saved;
    explicit NGuard(long long n) : saved(RadicalTuple::N) { RadicalTuple::N = n; }
    ~NGuard() { RadicalTuple::N = saved; }
};

std::complex<double> eval(const RadicalTuple &x) {
    const double pi = std::acos(-1.0);
    std::complex<double> v(0.0, 0.0);
    for (const auto &kv : x.terms) {
        double c = static_cast<double>(kv.second.numerator()) / static_cast<double>(kv.second.denominator());
        double ang = pi * static_cast<double>(kv.first.second) / static_cast<double>(RadicalTuple::N);
        v += c * std::sqrt(static_cast<double>(kv.first.first)) * std::complex<double>(std::cos(ang), std::sin(ang));
    }
    return v;
}

bool close(std::complex<double> a, std::complex<double> b) {
    return std::abs(a - b) <= 1e-9 * (1.0 + std::abs(a) + std::abs(b));
}

RadicalTuple random_element(std::mt19937 &g) {
    static const int ds[] = {1, 3, 5, 7, 15, 21};
    static const int dens[] = {1, 2, 3, 4, 5, 7};
    RadicalTuple r;
    int count = 1 + static_cast<int>(g() % 4);
    for (int i = 0; i < count; i++) {
        int num = static_cast<int>(g() % 11) - 5;
        int den = dens[g() % 6];
        int d = ds[g() % 6];
        long long j = static_cast<long long>(g() % static_cast<unsigned>(RadicalTuple::N));
        RadicalTuple::add_term(r.terms, Int(d), j, Rat(num, den));
    }
    return r;
}

RadicalTuple rat(int n, int d = 1) { return RadicalTuple(Rat(n, d)); }
RadicalTuple sqrtq(int n, int d = 1) { return RadicalTuple::Sqrt(Rat(n, d)); }
RadicalTuple angle(int n, int d) { return RadicalTuple::Angle(Rat(n, d)); }

} // namespace

#define CHECK_EQ(a, b) BOOST_REQUIRE_MESSAGE((a) == (b), #a " == " #b " failed: " << (a) << "  vs  " << (b))

BOOST_AUTO_TEST_CASE(known_identities)
{
    const RadicalTuple s2 = RadicalTuple::sqrt2();
    CHECK_EQ(s2 * s2, rat(2));
    CHECK_EQ(sqrtq(3) * sqrtq(3), rat(3));
    CHECK_EQ(sqrtq(12), rat(2) * sqrtq(3));
    CHECK_EQ(sqrtq(3, 4) * rat(2), sqrtq(3));
    CHECK_EQ(sqrtq(6), sqrtq(2) * sqrtq(3));
    CHECK_EQ(sqrtq(2), s2);
    CHECK_EQ(sqrtq(1, 2), s2 * rat(1, 2));
    CHECK_EQ(sqrtq(16, 25), rat(4, 5));
    CHECK_EQ(sqrtq(0), rat(0));
    CHECK_EQ(angle(1, 4) * angle(1, 4), rat(-1));
    CHECK_EQ(angle(1, 8) * angle(1, 8), angle(1, 4));
    CHECK_EQ(angle(1, 1), rat(1));
    CHECK_EQ(angle(1, 2), rat(-1));
    CHECK_EQ(angle(1, 8) + angle(-1, 8), s2); // 2 cos(pi/4) = sqrt2
    CHECK_EQ(angle(1, 8) - angle(-1, 8), angle(1, 4) * s2); // 2 i sin(pi/4) = i sqrt2
    CHECK_EQ((rat(1) + sqrtq(3)) * (rat(1) + sqrtq(3)), rat(4) + rat(2) * sqrtq(3));
    CHECK_EQ((sqrtq(5) - sqrtq(3)) * (sqrtq(5) + sqrtq(3)), rat(2));
}

BOOST_AUTO_TEST_CASE(sum_of_roots_of_unity_vanishes)
{
    for (long long n : {4LL, 8LL, 16LL}) {
        NGuard guard(n);
        RadicalTuple sum;
        for (int k = 0; k < 2 * n; k++) sum += RadicalTuple::Angle(Rat(k, 2 * n));
        BOOST_REQUIRE_MESSAGE(sum.isZero(), "sum of all (2N)-th roots of unity must be 0 for N = " << n << ", got " << sum);
    }
}

BOOST_AUTO_TEST_CASE(division_known_values)
{
    const RadicalTuple s2 = RadicalTuple::sqrt2();
    const RadicalTuple i = angle(1, 4);
    CHECK_EQ(rat(1) / (rat(1) + s2), s2 - rat(1));
    CHECK_EQ(rat(1) / (sqrtq(3) + sqrtq(5)), (sqrtq(5) - sqrtq(3)) * rat(1, 2));
    CHECK_EQ(rat(1) / angle(1, 8), angle(-1, 8));
    CHECK_EQ((rat(1) + i) / (rat(1) - i), i);
    CHECK_EQ(rat(1) / i, rat(0) - i);
    CHECK_EQ(rat(3) / rat(5), rat(3, 5));
    CHECK_EQ(sqrtq(3) / sqrtq(3), rat(1));
    CHECK_EQ(sqrtq(3) / rat(2), sqrtq(3, 4));
    CHECK_EQ(rat(1) / (rat(1) + sqrtq(3) + s2 * sqrtq(5)) * (rat(1) + sqrtq(3) + s2 * sqrtq(5)), rat(1));
}

BOOST_AUTO_TEST_CASE(division_by_zero_throws)
{
    bool threw = false;
    try {
        RadicalTuple r = rat(1) / rat(0);
        (void)r;
    } catch (...) {
        threw = true;
    }
    BOOST_REQUIRE_MESSAGE(threw, "division by zero must throw");
}

BOOST_AUTO_TEST_CASE(divide_by_the_square_root_of_two_matches_multiplication)
{
    std::mt19937 g(12345);
    const RadicalTuple s2 = RadicalTuple::sqrt2();
    for (int it = 0; it < 50; it++) {
        const RadicalTuple x = random_element(g);
        RadicalTuple a = x;
        a.divide_by_the_square_root_of_two(1).divide_by_the_square_root_of_two(1);
        CHECK_EQ(a, x * rat(1, 2));
        RadicalTuple b = x;
        b.divide_by_the_square_root_of_two(-2);
        CHECK_EQ(b, x * rat(2));
        RadicalTuple c = x;
        c.divide_by_the_square_root_of_two(3);
        CHECK_EQ(c, x * rat(1, 2) * (s2 * rat(1, 2)));
        RadicalTuple d = x;
        d.divide_by_the_square_root_of_two(-1);
        CHECK_EQ(d, x * s2);
        RadicalTuple e = x;
        e.divide_by_the_square_root_of_two(0);
        CHECK_EQ(e, x);
    }
}

BOOST_AUTO_TEST_CASE(angles_cos_and_sin)
{
    const RadicalTuple s2 = RadicalTuple::sqrt2();
    CHECK_EQ(RadicalTuple(1).multiply_cos(Rat(1, 8)), s2 * rat(1, 2));
    CHECK_EQ(RadicalTuple(1).multiply_isin(Rat(1, 8)), angle(1, 4) * s2 * rat(1, 2));
    CHECK_EQ(RadicalTuple(1).multiply_cos(Rat(1, 4)), rat(0));
    CHECK_EQ(RadicalTuple(1).multiply_isin(Rat(1, 4)), angle(1, 4));
    std::mt19937 g(777);
    for (int it = 0; it < 30; it++) {
        const RadicalTuple x = random_element(g);
        RadicalTuple y = x;
        y.counterclockwise(Rat(3, 8)).clockwise(Rat(3, 8));
        CHECK_EQ(y, x);
        RadicalTuple z = x;
        z.counterclockwise(Rat(1, 8));
        CHECK_EQ(z, x * angle(1, 8));
        BOOST_REQUIRE_MESSAGE(close(eval(z), eval(x) * std::polar(1.0, std::acos(-1.0) / 4.0)), "numeric rotation mismatch");
    }
    bool threw = false;
    try {
        RadicalTuple bad = rat(1);
        bad.counterclockwise(Rat(1, 7)); // not a multiple of 1/(2N)
    } catch (...) {
        threw = true;
    }
    BOOST_REQUIRE_MESSAGE(threw, "unsupported angle must throw");
}

static void field_axioms_for_current_N(int iterations, unsigned seed)
{
    std::mt19937 g(seed);
    const RadicalTuple zero, one = rat(1);
    for (int it = 0; it < iterations; it++) {
        const RadicalTuple a = random_element(g), b = random_element(g), c = random_element(g);
        CHECK_EQ(a + b, b + a);
        CHECK_EQ(a * b, b * a);
        CHECK_EQ((a + b) + c, a + (b + c));
        CHECK_EQ((a * b) * c, a * (b * c));
        CHECK_EQ(a * (b + c), a * b + a * c);
        CHECK_EQ(a - a, zero);
        CHECK_EQ(a * one, a);
        CHECK_EQ(a + zero, a);
        CHECK_EQ((a + b) * (a - b), a * a - b * b);
        BOOST_REQUIRE_MESSAGE(close(eval(a + b), eval(a) + eval(b)), "numeric + mismatch " << a << " , " << b);
        BOOST_REQUIRE_MESSAGE(close(eval(a - b), eval(a) - eval(b)), "numeric - mismatch " << a << " , " << b);
        BOOST_REQUIRE_MESSAGE(close(eval(a * b), eval(a) * eval(b)), "numeric * mismatch " << a << " , " << b);
        BOOST_REQUIRE_MESSAGE(close(eval(a.conjugate()), std::conj(eval(a))), "conjugate mismatch " << a);
        BOOST_REQUIRE_MESSAGE(std::abs(a.abs2() - std::norm(eval(a))) < 1e-9 * (1.0 + a.abs2()), "abs2 mismatch " << a);
        CHECK_EQ(a.real() + a.imag() * angle(1, 4), a);
        if (!b.isZero()) {
            CHECK_EQ((a * b) / b, a);
            CHECK_EQ(b * b.inverse(), one);
            BOOST_REQUIRE_MESSAGE(close(eval(a / b), eval(a) / eval(b)), "numeric / mismatch " << a << " , " << b);
        }
    }
}

BOOST_AUTO_TEST_CASE(field_axioms_N4)
{
    NGuard guard(4);
    field_axioms_for_current_N(100, 1u);
}

BOOST_AUTO_TEST_CASE(field_axioms_N8)
{
    NGuard guard(8);
    field_axioms_for_current_N(30, 2u);
}

BOOST_AUTO_TEST_CASE(field_axioms_N16)
{
    NGuard guard(16);
    field_axioms_for_current_N(10, 3u);
}

BOOST_AUTO_TEST_CASE(canonical_form_equal_values_equal_keys_and_hashes)
{
    const RadicalTuple s2 = RadicalTuple::sqrt2();
    const RadicalTuple x = (rat(1) + s2) * (rat(1) + s2); // 3 + 2 sqrt2 reached by two routes
    const RadicalTuple y = rat(3) + rat(2) * s2;
    CHECK_EQ(x, y);
    BOOST_REQUIRE_MESSAGE(x.valueEqual(y), "valueEqual must agree with ==");
    BOOST_REQUIRE_MESSAGE(!(x < y) && !(y < x), "equal values must be unordered");
    BOOST_REQUIRE_MESSAGE(hash_value(x) == hash_value(y), "equal values must hash equally");
    BOOST_REQUIRE_MESSAGE(!(x == rat(3)), "different values must differ");
    BOOST_REQUIRE_MESSAGE((rat(1) < rat(2)) != (rat(2) < rat(1)), "strict weak order on distinct values");
}

BOOST_AUTO_TEST_CASE(rational_conversions)
{
    CHECK_EQ(RadicalTuple(Rat(7, 3)), rat(7, 3));
    BOOST_REQUIRE_MESSAGE(rat(7, 3).to_rational() == Rat(7, 3), "to_rational");
    BOOST_REQUIRE_MESSAGE(rat(-5).toInt() == Int(-5), "toInt");
    BOOST_REQUIRE_MESSAGE(RadicalTuple(0).isZero() && RadicalTuple::Zero().isZero(), "Zero");
    BOOST_REQUIRE_MESSAGE(RadicalTuple::One() == rat(1), "One");
    bool threw = false;
    try {
        (void)RadicalTuple::sqrt2().to_rational();
    } catch (...) {
        threw = true;
    }
    BOOST_REQUIRE_MESSAGE(threw, "sqrt2 is not rational");
}

// The amplitudes of the exact HHL example (A = [[1,-1/3],[-1/3,1]], b = |1>, C = 1):
// success branch (1/4, 3/4), failure branch (-sqrt3/4, sqrt3/4); total probability 1.
BOOST_AUTO_TEST_CASE(hhl_example_amplitudes)
{
    const RadicalTuple success0 = rat(1, 4), success1 = rat(3, 4);
    const RadicalTuple fail0 = rat(0) - sqrtq(3, 16), fail1 = sqrtq(3, 16);
    const RadicalTuple total = success0 * success0 + success1 * success1 + fail0 * fail0 + fail1 * fail1;
    CHECK_EQ(total, rat(1));
    // RY(pi/3): cos(pi/6) = sqrt3/2, sin(pi/6) = 1/2.
    CHECK_EQ(sqrtq(3, 4) * sqrtq(3, 4) + rat(1, 2) * rat(1, 2), rat(1));
    // Pythagorean variant (A = [[4,1],[1,4]], C = 3): rotation entries 3/5 and 4/5 need no new radical.
    CHECK_EQ(rat(3, 5) * rat(3, 5) + rat(4, 5) * rat(4, 5), rat(1));
    CHECK_EQ(rat(1) - sqrtq(9, 25) * sqrtq(9, 25), rat(16, 25));
}
