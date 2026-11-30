/*****************************************************************************
 *  AUTOQ Tree Automata Library
 *
 *  Description:
 *    The 4-qubit HHL example of A. Zaman, H. J. Morrell and H. Y. Wong,
 *    "A Step-by-Step HHL Algorithm Walkthrough to Enhance Understanding of
 *    Critical Quantum Computing Concepts" (arXiv:2108.09004v4), Section III:
 *
 *        A = [[1, -1/3], [-1/3, 1]],  b = (0, 1)^T,  x = (3/8, 9/8)^T,
 *        eigenvalues 2/3 and 4/3, t = 3*pi/4, C = 1, two clock qubits.
 *
 *    Qubit numbering follows the paper's ket order |b c1 c0 a>: AutoQ qubit 1
 *    is b (the most significant bit), 2 is c1, 3 is c0, 4 is the ancilla a, so
 *    the amplitude of |b c1 c0 a> sits at index 8b + 4c1 + 2c0 + a.
 *
 *    The circuit is run gate by gate on an exact (RadicalTuple) automaton and
 *    compared with the states the paper lists: |psi_2> (Eq. 51), |psi_3>
 *    (Eq. 53), |psi_4> (Eq. 59), |psi_5> (Eq. 60) and the final 16-entry
 *    vector |psi_9> (Eq. 68: -0.4330, 0.2500, 0.4330, 0.7500, i.e.
 *    -sqrt3/4, 1/4, sqrt3/4, 3/4).  No amplitude is normalized away: the
 *    ancilla is not measured except in the last check.
 *
 *    The paper uses controlled-U, U^2, U^-1, QFT and the controlled RY(pi/3),
 *    RY(pi).  They are built from existing gates, except RY(pi/3), which needs
 *    cos(pi/6) = sqrt3/2 and is done with Automata::CRy.
 *
 *****************************************************************************/

#define BOOST_TEST_DYN_LINK
#define BOOST_TEST_MODULE HhlExample
#include <boost/test/unit_test.hpp>

#include <cstddef>
#include <initializer_list>
#include <string>
#include <utility>
#include <vector>

#include "autoq/aut_description.hh"
#include "autoq/complex/complex.hh"
#include "autoq/serialization/timbuk_serializer.hh"

#ifdef COMPLEX_RadicalTuple

namespace {

using Aut = AUTOQ::ConcreteAutomata;
using RT = AUTOQ::Complex::RadicalTuple;
using Rat = RT::Rat;
using Sym = AUTOQ::Symbol::Concrete;

constexpr int B = 1, C1 = 2, C0 = 3, A = 4; // |b c1 c0 a>

RT q(long n, long d = 1) { return RT(Rat(n, d)); }

// Perfect binary tree whose leaf i (qubit 1 = most significant bit) has amplitude amp[i].
Aut from_amplitudes(const std::vector<RT> &amp) {
    int n = 0;
    while ((std::size_t(1) << n) < amp.size()) ++n;
    Aut a;
    a.name = "expected";
    a.qubitNum = n;
    Aut::State next = 0;
    std::vector<Aut::State> layer{next++};
    a.finalStates.push_back(layer[0]);
    for (int d = 0; d < n; ++d) {
        std::vector<Aut::State> following;
        for (Aut::State s : layer) {
            const Aut::State l = next++;
            const Aut::State r = next++;
            a.transitions[Aut::SymbolTag(Sym(d + 1), 1)][s].insert(Aut::StateVector{l, r});
            following.push_back(l);
            following.push_back(r);
        }
        layer = std::move(following);
    }
    for (std::size_t i = 0; i < amp.size(); ++i)
        a.transitions[Aut::SymbolTag(Sym(amp[i]), 1)][layer[i]].insert(Aut::StateVector{});
    a.stateNum = next;
    return a;
}

std::vector<RT> vec(std::size_t size, std::initializer_list<std::pair<std::size_t, RT>> entries) {
    std::vector<RT> v(size);
    for (const auto &e : entries) v[e.first] = e.second;
    return v;
}

void check(const Aut &got, const std::vector<RT> &amp, const std::string &what) {
    const Aut want = from_amplitudes(amp);
    BOOST_REQUIRE_MESSAGE(got == want,
        what + ": got\n" + AUTOQ::Serialization::TimbukSerializer::Serialize(got) +
        "\nexpected\n" + AUTOQ::Serialization::TimbukSerializer::Serialize(want));
}

// Controlled-S and its inverse: controlled phase of +-pi/2 = T_c T_t CX Tdg_t CX.
void CS(Aut &a, int c, int t) { a.CX(c, t); a.Tdg(t); a.CX(c, t); a.T(t); a.T(c); }
void CSdg(Aut &a, int c, int t) { a.CX(c, t); a.T(t); a.CX(c, t); a.Tdg(t); a.Tdg(c); }

// U = e^{iAt} = 1/2 [[-1+i, 1+i], [1+i, -1+i]] = H diag(i, -1) H   (Eq. 36).
void CU(Aut &a, int c) { a.H(B); a.S(c); CS(a, c, B); a.H(B); }
// U^-1 = H diag(-i, -1) H   (Eq. 39).
void CUinv(Aut &a, int c) { a.H(B); a.Sdg(c); CSdg(a, c, B); a.H(B); }
// U^2 = U^-2 = [[0,-1],[-1,0]] = -X   (Eq. 37); controlled(-X) = Z_c CX.
void CU2(Aut &a, int c) { a.CX(c, B); a.Z(c); }

// The paper's QFT / IQFT on the clock register (c1 is the high bit), Eqs. (55)-(58), (62)-(63).
void QFT(Aut &a) { a.H(C1); CS(a, C0, C1); a.H(C0); a.Swap(C1, C0); }
void IQFT(Aut &a) { a.Swap(C1, C0); a.H(C0); CSdg(a, C0, C1); a.H(C1); }

} // namespace

// CRy(c, t, cos(theta/2), sin(theta/2)) with theta = pi/3: [[sqrt3/2, -1/2], [1/2, sqrt3/2]]
// on the target when the control is 1, for the control above and below the target.
BOOST_AUTO_TEST_CASE(CRy_both_control_orders)
{
    const Sym c(RT::Sqrt(Rat(3, 4))), s(q(1, 2));
    const RT r = RT::Sqrt(Rat(3, 4)); // sqrt3/2

    Aut a = Aut::zero(2); // |00>: control 0, nothing happens
    a.CRy(1, 2, c, s);
    check(a, vec(4, {{0, q(1)}}), "control 0");

    a = Aut::zero(2); a.X(1); // |10>, control above target
    a.CRy(1, 2, c, s);
    check(a, vec(4, {{2, r}, {3, q(1, 2)}}), "|10>, control 1 above target 2");

    a = Aut::zero(2); a.X(1); a.X(2); // |11>
    a.CRy(1, 2, c, s);
    check(a, vec(4, {{2, q(-1, 2)}, {3, r}}), "|11>, control 1 above target 2");

    a = Aut::zero(2); a.X(2); // |01>, control below target
    a.CRy(2, 1, c, s);
    check(a, vec(4, {{1, r}, {3, q(1, 2)}}), "|01>, control 2 below target 1");
}

BOOST_AUTO_TEST_CASE(hhl_walkthrough_step_by_step)
{
    const RT S3 = RT::Sqrt(Rat(3));          // sqrt3
    const RT I = RT::Angle(Rat(1, 4));       // i
    const RT s3_4 = S3 * q(1, 4);            // sqrt3/4 = 0.4330...

    Aut a = Aut::zero(4);
    check(a, vec(16, {{0, q(1)}}), "|psi_0> = |0000> (Eq. 49)");

    a.X(B);
    check(a, vec(16, {{8, q(1)}}), "|psi_1> = |1000> (Eq. 50)");

    a.H(C1); a.H(C0);
    check(a, vec(16, {{8, q(1, 2)}, {10, q(1, 2)}, {12, q(1, 2)}, {14, q(1, 2)}}),
          "|psi_2> (Eq. 51)");

    // Controlled-U^2 (c1) and controlled-U (c0): Eq. (53)
    CU2(a, C1); CU(a, C0);
    check(a, vec(16, {
              {2, q(1, 4) + I * q(1, 4)},   // (1+i)/4   |0010>
              {4, q(-1, 2)},                // -1/2      |0100>
              {6, q(1, 4) - I * q(1, 4)},   // (1-i)/4   |0110>
              {8, q(1, 2)},                 // 1/2       |1000>
              {10, q(-1, 4) + I * q(1, 4)}, // (-1+i)/4  |1010>
              {14, q(-1, 4) - I * q(1, 4)}  // (-1-i)/4  |1110>
          }), "|psi_3> (Eq. 53)");

    // Inverse QFT on the clock register: Eq. (59), eigenvalues encoded as |01> and |10>.
    IQFT(a);
    check(a, vec(16, {{2, q(1, 2)}, {4, q(-1, 2)}, {10, q(1, 2)}, {12, q(1, 2)}}),
          "|psi_4> (Eq. 59)");

    // Controlled rotation of the ancilla, Eq. (48): RY(pi) controlled by c0 (RY(pi) = X Z),
    // RY(pi/3) controlled by c1 with cos(pi/6) = sqrt3/2 and sin(pi/6) = 1/2.
    a.CZ(C0, A); a.CX(C0, A);
    a.CRy(C1, A, Sym(RT::Sqrt(Rat(3, 4))), Sym(q(1, 2)));
    check(a, vec(16, {
              {3, q(1, 2)},    // |0011>
              {4, q(0) - s3_4}, // -sqrt3/4 |0100>
              {5, q(-1, 4)},   // -1/4     |0101>
              {11, q(1, 2)},   // |1011>
              {12, s3_4},      // sqrt3/4  |1100>
              {13, q(1, 4)}    // 1/4      |1101>
          }), "|psi_5> (Eq. 60)");

    // QFT, inverse controlled-U^2 / U^-1, Hadamards on the clock: Eqs. (62)-(66).
    QFT(a);
    CU2(a, C1); CUinv(a, C0);
    a.H(C1); a.H(C0);
    check(a, vec(16, {
              {0, q(0) - s3_4}, // -0.4330  |0000>
              {1, q(1, 4)},     //  0.2500  |0001>
              {8, s3_4},        //  0.4330  |1000>
              {9, q(3, 4)}      //  0.7500  |1001>
          }), "|psi_9> (Eq. 68)");

    // Keep only the ancilla = |1> branch: amplitudes 1/4 and 3/4, ratio 1:9 for |x0|^2 : |x1|^2.
    check(a.measure(A, true), vec(16, {{1, q(1, 4)}, {9, q(3, 4)}}), "ancilla = 1 (Eq. 67, unnormalized)");
}

#else

BOOST_AUTO_TEST_CASE(requires_radical_tuple)
{
    BOOST_TEST_MESSAGE("The HHL example needs sqrt(3); build with COMPLEX_RadicalTuple.");
}

#endif
