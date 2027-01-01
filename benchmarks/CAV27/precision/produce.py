#!/usr/bin/env python3
# Our own family, not taken from a paper: can floating-point tolerances change a verdict?
#   q[0..k-1] are put into the uniform superposition; w[0..k-3] are ancillas and w[k-2] is a flag.
#   circuit.qasm  computes and uncomputes the AND of q        -> the postcondition holds
#   buggy.qasm    also flips the flag where all q are 1       -> violated, by one branch of
#                                                                amplitude 2^{-k/2}
# usage: produce.py [k ...]   (default: the sizes in the paper)
import sys
from pathlib import Path

for k in [int(a) for a in sys.argv[1:]] or [4, 10, 20, 25, 26, 27, 28]:
    folder = Path(__file__).resolve().parent / f"{k:02d}"
    folder.mkdir(exist_ok=True)
    chain = ["ccx q[0], q[1], w[0];\n"] + [f"ccx w[{i - 1}], q[{i + 1}], w[{i}];\n" for i in range(1, k - 2)]
    flip = [f"ccx w[{k - 3}], q[{k - 1}], w[{k - 2}];\n"]
    header = f'OPENQASM 3;\ninclude "stdgates.inc";\nqubit[{k}] q;\nqubit[{k - 1}] w;\n'
    header += "".join(f"h q[{i}];\n" for i in range(k))
    (folder / "circuit.qasm").write_text(header + "".join(chain + chain[::-1]))
    (folder / "buggy.qasm").write_text(header + "".join(chain + flip + chain[::-1]))
    (folder / "pre.hsl").write_text(f"Extended Dirac\n{{|0>}}^{k} q ⊗ {{|0>}}^{k - 1} w\n")
    (folder / "post.hsl").write_text(f"Extended Dirac\n{{|0> + |1>}}^{k} q ⊗ {{|0>}}^{k - 1} w\n")
