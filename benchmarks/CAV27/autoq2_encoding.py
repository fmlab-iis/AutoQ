#!/usr/bin/env python3
"""Checks one CAV27 triple with AutoQ 2.0, command `autoq ver` (run by CAV27_compare.sh).

usage: autoq2_encoding.py PROGRAM [CIRCUIT] [DIR]
  PROGRAM  teleport, rus or grover/NN (a folder next to this file)
  CIRCUIT  circuit.qasm (default) or buggy.qasm, or symbolic for circuit.qasm of rus with the
           symbolic input of pre.hsl instead of the reference qubit
  DIR      where the input files of AutoQ 2.0 are written (default: a temporary folder)
env:   AUTOQ2_BIN  the executable (default: tools/autoq2/build/cli/autoq)

AutoQ 2.0 does not support reset, so coin_flip and hhl are left out. Gates are never changed:
  teleport  our files as they are
  grover    our files, plus the loop invariant below
  rus       a reference qubit stands for the arbitrary input, as for QisMC, plus the loop
            invariant below. `symbolic` shows why: that run did not finish in our trials.

AutoQ 2.0 does not compute loop invariants; it checks the one that the user supplies. A set of
states is an invariant for it if the loop body maps the set into itself up to scaling. Linear
combinations do not count, so the fixpoint of our tool is not an invariant in general. Both
invariants below are therefore written by hand, those of grover with sums over basis states.

rus_bug gets the invariant of the correct program. AutoQ 2.0 rejects it, which is not a proof
that the postcondition is violated; the result is then REJECTED. A finite set cannot help:
each round of the wrong loop rotates the input by an irrational multiple of pi.
"""
import os
import re
import resource
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
AUTOQ2 = os.environ.get("AUTOQ2_BIN", str(HERE / "tools/autoq2/build/cli/autoq"))


def hsl(states):
    return "Extended Dirac\n{" + ", ".join(states) + "}\n"


def main():
    program = sys.argv[1]
    source = HERE / program
    variant = sys.argv[2] if len(sys.argv) > 2 else "circuit.qasm"
    circuit = (source / ("circuit.qasm" if variant == "symbolic" else variant)).read_text()
    pre, post = (source / "pre.hsl").read_text(), (source / "post.hsl").read_text()
    family, _, size = program.partition("/")

    if family == "teleport":
        invariant = None
    elif family == "rus" and variant == "symbolic":
        # The same invariant as below, for the input a|0> + b|1>.
        invariant = hsl(["a|10> + b|11>",
                         "(a + i*sqrt2*b)|00> + (b + i*sqrt2*a)|01> + (i*a)|10> + (i*b)|11>"])
    elif family == "rus":
        # The reference qubit r is appended. By linearity, |0>|0>_r + |1>|1>_r stands for
        # a|0> + b|1> with all a and b. Coordinates: |ancilla, target, r>.
        circuit, count = re.subn(r"qubit\[2\]", "qubit[3]", circuit)
        assert count == 1
        pre = hsl(["|000> + |011>"])
        result = "|000> + (i*sqrt2)|010> + (i*sqrt2)|001> + |011>"
        post = hsl([result])
        # Before the first round, and after any round: success (ancilla 0) or the input again.
        invariant = hsl(["|100> + |111>", result + " + i|100> + i|111>"])
    elif family == "grover":
        # Counter 0: the uniform superposition of the n search qubits. Counter 1: that of the
        # marked items 00j. The n-3 ancillas are 0.
        k, ancillas = int(size) - 2, "0" * (int(size) - 3)
        invariant = hsl([f"∑|i|=2,|j|={k} |ij0{ancillas}>", f"∑|j|={k} |00j1{ancillas}>"])
    else:
        raise SystemExit(f"AutoQ 2.0 cannot express {program}")

    folder = Path(sys.argv[3]) if len(sys.argv) > 3 else Path(tempfile.mkdtemp(prefix="autoq2_"))
    folder.mkdir(parents=True, exist_ok=True)
    files = {"pre.hsl": pre, "post.hsl": post}
    if invariant is not None:
        circuit, count = re.subn(r"^(while \(.*\) \{).*$", r"\1 // loop-invariant.hsl", circuit, flags=re.M)
        assert count == 1
        files["loop-invariant.hsl"] = invariant
    files["circuit.qasm"] = circuit
    for name, text in files.items():
        (folder / name).write_text(text)

    start = time.time()
    run = subprocess.run([AUTOQ2, "ver", *(str(folder / f) for f in ("pre.hsl", "circuit.qasm", "post.hsl"))],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    end = time.time()
    print(run.stdout)
    verdict = re.search(r"The verification process \[(OK|failed)\]", run.stdout)
    if run.returncode != 0 or not verdict:
        raise SystemExit(128 - run.returncode if run.returncode < 0 else 1)
    print(f"Total: {end - start:.6f}s")
    print(f"Memory: {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024}MB")
    if "⊈ I" in run.stdout:
        print("Result: REJECTED (the loop invariant)")
    else:
        print(f"Result: {'VALID' if verdict[1] == 'OK' else 'INVALID'}")


main()
