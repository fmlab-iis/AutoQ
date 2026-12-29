#!/usr/bin/python3
# Grover's algorithm as the while program of Fig. 8, with M/N = 1/4 and R = 1.
#
#   [|0>_q<0| (x) |0>_r<0|]                                -> pre.hsl
# 1:  q := H^{(x)d} q;
# 2:  while M[r] = 1 do                                    -> while (!outcome[r]) {   (invariant inferred automatically)
# 3:      q := U_omega q;
# 4:      q := H^{(x)d} q;
# 5:      q := Ph q;
# 6:      q := H^{(x)d} q;
# 7:      r := U_+ r;
# 8:  od;
# 9:  if (box m . N[q] = m -> skip) fi;                    -> computational-basis measurement of q
# 10: assert(q, sum_i |s_i><s_i|);                         -> post.hsl
#
# Notation: d = n search qubits q = qb[0..n-1]; the counter r is one qubit qb[n]
# (R = 1, so r in {0, 1}); qb[n+1..] are ancillas of the (n-1)-controlled X inside Ph.
#   M0 = |R><R|_r  <=>  outcome[n] = 1 (exit);   M1 = M0^perp  <=>  outcome[n] = 0 (continue)
#   |psi> = 2^{-d/2} sum_x |x>,  P_0 = |psi><psi|,  G = (2|psi><psi| - I) U_omega
#   U_omega flips the sign of the M = N/4 marked items 00x;  theta = pi/6,  (2R+1)theta = pi/2
#   P_n = G^n P_0 G^n^dagger,  so  P_1 = G P_0 G^dagger with |G psi> = (2/sqrt N) sum_x |00x>.
# No loop-invariant.hsl is written: the invariant is inferred automatically
# (for reference it is sum_{n=0}^{R} P_n (x) |n><n| of Fig. 8, lines 2 and 7).
import sys
from pathlib import Path
# common.py lives in benchmarks/all/; works from benchmarks/all/<name>/ and benchmarks/CAV27/<name>/
_here = Path(__file__).resolve().parent
for _d in (_here.parent, _here.parent.parent / "all"):
    if (_d / "common.py").exists():
        sys.path.insert(0, str(_d))
        break
from common import ensure_bench_dir_for_n, write_hsl, parse_sizes

sizes = parse_sizes(3, 22, min_n=3)


def mcx(f, ctrls, tgt, anc):
    k = len(ctrls)
    if k == 1:
        f.write(f"cx qb[{ctrls[0]}], qb[{tgt}];\n")
        return
    if k == 2:
        f.write(f"ccx qb[{ctrls[0]}], qb[{ctrls[1]}], qb[{tgt}];\n")
        return
    chain = [(ctrls[0], ctrls[1], anc[0])]
    for i in range(1, k - 2):
        chain.append((anc[i - 1], ctrls[i + 1], anc[i]))
    for a, b, c in chain:
        f.write(f"ccx qb[{a}], qb[{b}], qb[{c}];\n")
    f.write(f"ccx qb[{anc[k - 3]}], qb[{ctrls[k - 1]}], qb[{tgt}];\n")
    for a, b, c in reversed(chain):
        f.write(f"ccx qb[{a}], qb[{b}], qb[{c}];\n")


def hadamards(f, n):
    for i in range(n):
        f.write(f"h qb[{i}];\n")


def loop_body(f, n, r, anc):
    f.write("// line 3: q := U_omega q  (phase flip on the marked items 00x)\n")
    f.write("x qb[0];\nx qb[1];\ncz qb[0], qb[1];\nx qb[0];\nx qb[1];\n")
    f.write("// line 4: q := H^{(x)d} q\n")
    hadamards(f, n)
    f.write("// line 5: q := Ph q,  Ph = 2|0><0| - I = -(X^n . C^{n-1}Z . X^n)\n")
    for i in range(n):
        f.write(f"x qb[{i}];\n")
    f.write(f"h qb[{n - 1}];\n")
    mcx(f, list(range(n - 1)), n - 1, anc)
    f.write(f"h qb[{n - 1}];\n")
    for i in range(n):
        f.write(f"x qb[{i}];\n")
    f.write("x qb[0];\nz qb[0];\nx qb[0];\nz qb[0];\n")
    f.write("// line 6: q := H^{(x)d} q\n")
    hadamards(f, n)
    f.write("// line 7: r := U_+ r  (R = 1: increment of the 1-qubit counter)\n")
    f.write(f"x qb[{r}];\n")


for n in sizes:
    n_str = ensure_bench_dir_for_n(n)
    r = n
    anc = list(range(n + 1, n + 1 + max(n - 3, 0)))
    total = n + 1 + len(anc)
    tail = '0' * len(anc)

    with open(n_str + '/circuit.qasm', 'w') as f:
        f.write("OPENQASM 3;\n")
        f.write('include "stdgates.inc";\n')
        f.write(f"qubit[{total}] qb;\n")
        f.write(f"bit[{total}] outcome;\n\n")
        f.write("// line 1: q := H^{(x)d} q\n")
        hadamards(f, n)
        f.write("\n// line 2: while M[r] = 1 do   (M0 = |R><R|: outcome 1 exits the loop)\n")
        f.write(f"outcome[{r}] = measure qb[{r}];\n")
        f.write(f"while (!outcome[{r}]) {{\n")
        loop_body(f, n, r, anc)
        f.write(f"outcome[{r}] = measure qb[{r}];\n")
        f.write("}  // line 8: od\n\n")
        f.write("// line 9: if (box m . N[q] = m -> skip) fi  (measure q in the computational basis)\n")
        # aqhl requires every measurement to be followed by if/while, so N[q] is written as
        # one measurement per qubit, each followed by an empty (skip) if.
        for i in range(n):
            f.write(f"outcome[{i}] = measure qb[{i}];\n")
            f.write(f"if (outcome[{i}]) {{\n}}\n")
        f.write("// line 10: assert(q, sum_i |s_i><s_i|)  is checked against post.hsl\n")

    # [|0>_q<0| (x) |0>_r<0|]
    write_hsl(n_str + '/pre.hsl', '{c1 |' + '0' * total + '>}\n')

    # [ok: sum_i |s_i><s_i| (x) |R><R|]: marked basis states 00x, r = R = 1
    write_hsl(n_str + '/post.hsl',
              '{c1 |00i1' + tail + '> : |i|=' + str(n - 2) + '}\n')

# cp -rl {03,04,05,06,07,08,09,10,11,12,13} ../../CAV27/GroverQuarterWhile/