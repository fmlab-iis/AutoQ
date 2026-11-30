#ifndef _AUTOQ_RADICALTUPLE_HH_
#define _AUTOQ_RADICALTUPLE_HH_

// RadicalTuple: exact complex numbers of the form
//
//     sum_t  q_t * sqrt(d_t) * zeta^(j_t),    zeta = exp(i*pi/N),
//
// where q_t is an arbitrary rational, d_t is an ODD SQUAREFREE positive integer,
// and 0 <= j_t < N (N is a power of two, N >= 4).  Because N is a power of two,
// {zeta^j : 0 <= j < N} is a Q-basis of Q(zeta_{2N}), and the sqrt(d) for distinct
// odd squarefree d are linearly independent over Q(zeta_{2N}); hence the
// representation is CANONICAL and operator== is value equality.
//
//   * sqrt(2) = zeta^(N/4) - zeta^(3N/4) lives inside the cyclotomic part,
//     so no separate 1/sqrt2^k exponent is stored.
//   * zeta^N = -1 is used to keep 0 <= j < N.
//   * The set is a field: operator/ is exact (conjugate/norm method) and never
//     fails except for division by zero.
//
// Differences w.r.t. nTuple / FiveTuple: arbitrary rational denominators and
// arbitrary square roots are allowed; there is no kk field.

#include <cmath>
#include <complex>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
#include <sstream>
#include <algorithm>
#include <type_traits>
#include <boost/rational.hpp>
#include <boost/integer/common_factor.hpp>
#include <boost/multiprecision/cpp_int.hpp>
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wold-style-cast"
#include <boost/functional/hash.hpp>
#pragma GCC diagnostic pop
#include "autoq/error.hh"
#include "autoq/complex/fivetuple.hh"
#include "z3/z3++.h"

namespace AUTOQ
{
    namespace Complex
    {
        struct RadicalTuple;
    }
}

struct AUTOQ::Complex::RadicalTuple {
    using Int = boost::multiprecision::cpp_int;
    using Rat = boost::rational<Int>;
    using Key = std::pair<Int, long long>; // (odd squarefree d, exponent j of zeta)

    inline static long long N = 4; // zeta = exp(i*pi/N); N must be a power of two, N >= 4
    std::map<Key, Rat> terms;      // only non-zero coefficients are stored

    // Dummy "sqrt2^k exponent", kept only for source compatibility with code written for
    // the FiveTuple/nTuple representations (e.g. SymbolicComplex::max_k and
    // adjust_k_and_discard).  This representation has no such exponent, so the value is
    // ignored by ==, <, hash_value and all arithmetic.
    Int kk_;

    template <typename T, typename = std::enable_if_t<std::is_convertible<T, Rat>::value>>
    RadicalTuple(T in) : terms(), kk_(0) {
        Rat r = in;
        if (r != Rat(0))
            terms[Key(Int(1), 0)] = r;
    }
    RadicalTuple() : terms(), kk_(0) {}

    Int& k() { return kk_; }
    const Int& k() const { return kk_; }
    void increase_k() { ++kk_; }
    void adjust_k(const Int &dk) { kk_ += dk; }

    static void check_N() {
        if (N < 4 || (N & (N - 1)) != 0) {
            THROW_AUTOQ_ERROR("RadicalTuple requires N to be a power of two with N >= 4.");
        }
    }
    // Add c * sqrt(d) * zeta^j into m, normalizing j into [0, N) (zeta^N = -1).
    static void add_term(std::map<Key, Rat> &m, const Int &d, long long j, Rat c) {
        const long long M = 2 * N;
        j %= M;
        if (j < 0) j += M;
        if (j >= N) {
            j -= N;
            c = -c;
        }
        Key key(d, j);
        auto it = m.find(key);
        if (it == m.end()) {
            if (c != Rat(0)) m.emplace(key, c);
        } else {
            it->second += c;
            if (it->second == Rat(0)) m.erase(it);
        }
    }

    static RadicalTuple Angle(const Rat &theta) { // exp(2*pi*i*theta)
        return RadicalTuple(1).counterclockwise(theta);
    }
    static RadicalTuple One() { return RadicalTuple(1); }
    static RadicalTuple Zero() { return RadicalTuple(0); }
    static RadicalTuple Rand() {
        RadicalTuple r;
        int val = std::rand() % 5;
        if (val != 0) {
            static const int ds[] = {1, 3, 5};
            add_term(r.terms, Int(ds[std::rand() % 3]), std::rand() % N, Rat(val));
        }
        return r;
    }
    static RadicalTuple sqrt2() {
        check_N();
        RadicalTuple r;
        add_term(r.terms, Int(1), N / 4, Rat(1));
        add_term(r.terms, Int(1), 3 * N / 4, Rat(-1));
        return r;
    }
    // sqrt(q) for a non-negative rational q, e.g. Sqrt(Rat(3,4)) = sqrt(3)/2.
    static RadicalTuple Sqrt(const Rat &q) {
        if (q < Rat(0)) {
            THROW_AUTOQ_ERROR("Sqrt of a negative number is not supported.");
        }
        if (q == Rat(0)) return RadicalTuple();
        // sqrt(n/m) = sqrt(n*m) / m
        Int t = q.numerator() * q.denominator();
        Int s = 1; // square part
        Int f = 1; // squarefree part
        for (Int p = 2; p * p <= t; p += (p == 2 ? 1 : 2)) {
            int e = 0;
            while (t % p == 0) {
                t /= p;
                ++e;
            }
            for (int i = 0; i < e / 2; ++i) s *= p;
            if (e % 2 == 1) f *= p;
        }
        if (t > 1) f *= t;
        const bool has2 = (f % 2 == 0);
        const Int d = has2 ? Int(f / 2) : f;
        RadicalTuple r;
        add_term(r.terms, d, 0, Rat(s, q.denominator()));
        if (has2) r = r * sqrt2();
        return r;
    }

    // Prints in ExtendedDirac syntax so that serialized automata can be parsed back:
    //     (q)*ei2pi(j/(2N)) + ...        (rational q, zeta^j = ei2pi(j/(2N)))
    // Terms with a radical sqrt(d), d > 1, are printed as (q)*sqrt(d)*...; the
    // ExtendedDirac grammar has no sqrt function, so those cannot be parsed back.
    friend std::ostream& operator<<(std::ostream& os, const RadicalTuple& obj) {
        if (obj.terms.empty()) return os << "0";
        bool first = true;
        for (const auto &kv : obj.terms) {
            if (!first) os << " + ";
            first = false;
            const Rat &q = kv.second;
            os << "(" << q.numerator();
            if (q.denominator() != 1) os << "/" << q.denominator();
            os << ")";
            if (kv.first.first != 1) os << "*sqrt(" << kv.first.first << ")";
            if (kv.first.second != 0) os << "*ei2pi(" << kv.first.second << "/" << 2 * N << ")";
        }
        return os;
    }

    RadicalTuple operator+(const RadicalTuple &o) const {
        RadicalTuple r = *this;
        for (const auto &kv : o.terms)
            add_term(r.terms, kv.first.first, kv.first.second, kv.second);
        return r;
    }
    RadicalTuple& operator+=(const RadicalTuple &o) { *this = *this + o; return *this; }
    RadicalTuple operator-(const RadicalTuple &o) const {
        RadicalTuple r = *this;
        for (const auto &kv : o.terms)
            add_term(r.terms, kv.first.first, kv.first.second, -kv.second);
        return r;
    }
    RadicalTuple operator*(const RadicalTuple &o) const {
        RadicalTuple r;
        for (const auto &a : terms) {
            for (const auto &b : o.terms) {
                // sqrt(g*a') * sqrt(g*b') = g * sqrt(a'*b') for coprime squarefree a', b'
                Int g = boost::integer::gcd(a.first.first, b.first.first);
                Int d = (a.first.first / g) * (b.first.first / g);
                add_term(r.terms, d, a.first.second + b.first.second, a.second * b.second * Rat(g));
            }
        }
        return r;
    }
    RadicalTuple operator/(const RadicalTuple &o) const { return (*this) * o.inverse(); }

    // Exact inverse: multiply by all Galois conjugates (one sign flip per odd prime
    // sqrt(p), then zeta -> zeta^(1+N/2^s) for s = 0, 1, ...) until a rational remains.
    RadicalTuple inverse() const {
        check_N();
        if (terms.empty()) {
            THROW_AUTOQ_ERROR("Division by zero.");
        }
        RadicalTuple cur = *this;
        RadicalTuple mult(1);
        std::set<Int> primes;
        for (const auto &kv : terms)
            collect_primes(kv.first.first, primes);
        for (const Int &p : primes) {
            RadicalTuple c = cur.sigma_prime(p);
            cur = cur * c;
            mult = mult * c;
        }
        int L = 0;
        for (long long x = N; x > 1; x >>= 1) ++L;
        for (int s = 0; s < L; ++s) {
            RadicalTuple c = cur.sigma_level(s);
            cur = cur * c;
            mult = mult * c;
        }
        if (cur.terms.size() != 1 || cur.terms.begin()->first != Key(Int(1), 0)) {
            THROW_AUTOQ_ERROR("Internal error: the norm is not rational.");
        }
        Rat r = cur.terms.begin()->second;
        return mult.scaled(Rat(1) / r);
    }

    RadicalTuple& fraction_simplification() { return *this; } // representation is already canonical
    // Multiply by (1/sqrt2)^times; negative times multiplies by sqrt2^(-times).
    RadicalTuple& divide_by_the_square_root_of_two(int times = 1) {
        if (times > 0) {
            for (int i = 0; i < times / 2; ++i) *this = scaled(Rat(1, 2));
            if (times % 2 == 1) *this = (*this * sqrt2()).scaled(Rat(1, 2));
        } else if (times < 0) {
            const int n = -times;
            for (int i = 0; i < n / 2; ++i) *this = scaled(Rat(2));
            if (n % 2 == 1) *this = *this * sqrt2();
        }
        return *this;
    }
    // Multiply by exp(2*pi*i*theta); theta must satisfy 2*N*theta in Z.
    RadicalTuple& counterclockwise(const Rat &theta) {
        check_N();
        Rat x = Rat(2 * N) * theta;
        if (x.denominator() != 1) {
            THROW_AUTOQ_ERROR("This angle is not supported under the current N.");
        }
        const Int M = 2 * N;
        Int tt = x.numerator() % M;
        if (tt < 0) tt += M;
        const long long t = static_cast<long long>(tt);
        std::map<Key, Rat> result;
        for (const auto &kv : terms)
            add_term(result, kv.first.first, kv.first.second + t, kv.second);
        terms = result;
        return *this;
    }
    RadicalTuple& clockwise(const Rat &theta) { return counterclockwise(-theta); }

    RadicalTuple& multiply_cos(const Rat &theta) {
        auto c1 = *this;
        auto c2 = *this;
        *this = (c1.counterclockwise(theta) + c2.counterclockwise(-theta)).divide_by_the_square_root_of_two(2);
        return *this;
    }
    RadicalTuple& multiply_isin(const Rat &theta) {
        auto c1 = *this;
        auto c2 = *this;
        *this = (c1.counterclockwise(theta) - c2.counterclockwise(-theta)).divide_by_the_square_root_of_two(2);
        return *this;
    }

    RadicalTuple conjugate() const {
        RadicalTuple r;
        for (const auto &kv : terms)
            add_term(r.terms, kv.first.first, -kv.first.second, kv.second);
        return r;
    }
    RadicalTuple real() const { return (*this + conjugate()).scaled(Rat(1, 2)); }
    RadicalTuple imag() const {
        RadicalTuple diff = *this - conjugate();
        diff.counterclockwise(Rat(3, 4)); // multiply by -i
        return diff.scaled(Rat(1, 2));
    }

    Int toInt() const {
        auto r = to_rational();
        if (r.denominator() != 1) {
            THROW_AUTOQ_ERROR("A rational with denominator not equal to 1 cannot be converted to an integer.");
        }
        return r.numerator();
    }
    Rat to_rational() const {
        if (terms.empty()) return Rat(0);
        if (terms.size() != 1 || terms.begin()->first != Key(Int(1), 0)) {
            THROW_AUTOQ_ERROR("A non-rational number cannot be converted to a rational number.");
        }
        return terms.begin()->second;
    }
    // Only when N = 4, all d = 1 and every denominator is a power of two.
    AUTOQ::Complex::FiveTuple toFiveTuple() const {
        if (N != 4) {
            THROW_AUTOQ_ERROR("toFiveTuple() requires N = 4.");
        }
        long long emax = 0;
        for (const auto &kv : terms) {
            if (kv.first.first != 1) {
                THROW_AUTOQ_ERROR("This number has a radical other than sqrt2 and cannot be converted to a FiveTuple.");
            }
            Int den = kv.second.denominator();
            long long e = 0;
            while (den % 2 == 0) {
                den /= 2;
                ++e;
            }
            if (den != 1) {
                THROW_AUTOQ_ERROR("The denominator is not a power of 2.");
            }
            emax = std::max(emax, e);
        }
        AUTOQ::Complex::FiveTuple f;
        for (const auto &kv : terms) {
            Int den = kv.second.denominator();
            long long e = 0;
            while (den % 2 == 0) {
                den /= 2;
                ++e;
            }
            f.at(static_cast<size_t>(kv.first.second)) =
                kv.second.numerator() * boost::multiprecision::pow(Int(2), static_cast<unsigned>(emax - e));
        }
        f.at(4) = 2 * emax;
        return f;
    }
    z3::expr realToSMT(z3::context &ctx) const { return toFiveTuple().realToSMT(ctx); }
    std::string realToSMT() const {
        z3::context ctx;
        return realToSMT(ctx).to_string();
    }
    z3::expr imagToSMT(z3::context &ctx) const { return toFiveTuple().imagToSMT(ctx); }
    std::string imagToSMT() const {
        z3::context ctx;
        return imagToSMT(ctx).to_string();
    }

    double abs2() const {
        const double PI = std::acos(-1.0);
        std::complex<double> v(0.0, 0.0);
        for (const auto &kv : terms) {
            double c = static_cast<double>(kv.second.numerator()) / static_cast<double>(kv.second.denominator());
            double r = std::sqrt(static_cast<double>(kv.first.first));
            double ang = PI * static_cast<double>(kv.first.second) / static_cast<double>(N);
            v += c * r * std::complex<double>(std::cos(ang), std::sin(ang));
        }
        return std::norm(v);
    }
    bool isZero() const { return terms.empty(); }
    bool valueEqual(const RadicalTuple &o) const { return terms == o.terms; } // canonical form
    bool operator==(const RadicalTuple &o) const { return terms == o.terms; }
    bool operator<(const RadicalTuple &o) const { return terms < o.terms; }
    void back_to_zero() { terms.clear(); }

    friend std::size_t hash_value(const RadicalTuple &x) {
        std::size_t seed = 0;
        for (const auto &kv : x.terms) {
            boost::hash_combine(seed, kv.first.first);
            boost::hash_combine(seed, kv.first.second);
            boost::hash_combine(seed, kv.second.numerator());
            boost::hash_combine(seed, kv.second.denominator());
        }
        return seed;
    }

private:
    RadicalTuple scaled(const Rat &q) const {
        RadicalTuple r;
        if (q == Rat(0)) return r;
        for (const auto &kv : terms)
            r.terms[kv.first] = kv.second * q;
        return r;
    }
    // sqrt(p) -> -sqrt(p) for the odd prime p, everything else fixed
    RadicalTuple sigma_prime(const Int &p) const {
        RadicalTuple r;
        for (const auto &kv : terms)
            r.terms[kv.first] = (kv.first.first % p == 0) ? Rat(-kv.second) : kv.second;
        return r;
    }
    // zeta -> zeta^(1 + N/2^s); on exponents divisible by 2^s this is a sign (-1)^(j/2^s)
    RadicalTuple sigma_level(int s) const {
        RadicalTuple r;
        for (const auto &kv : terms)
            r.terms[kv.first] = (((kv.first.second >> s) & 1) != 0) ? Rat(-kv.second) : kv.second;
        return r;
    }
    static void collect_primes(Int d, std::set<Int> &ps) {
        for (Int p = 3; p * p <= d; p += 2) {
            if (d % p == 0) {
                ps.insert(p);
                while (d % p == 0) d /= p;
            }
        }
        if (d > 1) ps.insert(d);
    }
};

#endif
