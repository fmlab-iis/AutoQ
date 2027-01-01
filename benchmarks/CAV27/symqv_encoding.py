#!/usr/bin/env python3
"""Checks one CAV27 program with symQV (run by CAV27_compare.sh).

usage: symqv_encoding.py PROGRAM [bug|nospec]
  PROGRAM  teleport or grover/NN
  bug      teleport: the corrections of buggy.qasm; grover: the cz of the oracle is removed
  nospec   control run without the specification; it must be satisfiable, otherwise the
           encoding contradicts itself and a proof means nothing
env:   SYMQV_DIR  the symQV repository (default: tools/symqv)
       DREAL      the dReal executable (default: tools/dreal/opt/dreal/4.21.06.2/bin/dreal)

symQV supports neither while loops nor gates after a measurement, so these are rewritten
programs: teleport uses deferred measurement and its amplitude a is real; in grover the loop is
unrolled once (R = 1), so no loop is verified. dReal decides up to delta = 1e-4, and the
specification has a tolerance of 1e-2. unsat = proved, delta-sat = violated.
"""
import os
import re
import resource
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, os.environ.get("SYMQV_DIR", str(HERE / "tools/symqv")))
import numpy as np
import symqv.lib.solver as symqv_solver
from symqv.lib.expressions.complex import Complexes
from symqv.lib.expressions.qbit import Qbits
from symqv.lib.models.circuit import Circuit, Method
from symqv.lib.operations.gates import CCX, CNOT, CZ, H, X, Z, custom_gate
from symqv.lib.utils.helpers import (are_qbits_adjacent, are_qbits_reversed, identity_pad_gate,
                                     swap_transform_non_adjacent_gate)
from z3 import And, Not

symqv_solver.dreal_path = os.environ.get("DREAL", str(HERE / "tools/dreal/opt/dreal/4.21.06.2/bin/dreal"))
TOLERANCE = 1e-2
GATES = {"x": X, "h": H, "z": Z, "cx": CNOT, "cz": CZ, "ccx": CCX}
MATRICES = {"x": np.array([[0, 1], [1, 0]]), "z": np.array([[1, 0], [0, -1]]),
            "h": np.array([[1, 1], [1, -1]]) / 2 ** 0.5}


def read_gates(path):
    """Gates of our OpenQASM file in order; the loop header and the measurements are skipped."""
    n, gates = 0, []
    for line in path.read_text().splitlines():
        line = line.split("//")[0].strip()
        if m := re.match(r"qubit\[(\d+)\]", line):
            n = int(m[1])
        m = re.match(r"(\w+) (qb\[.*);", line)
        if m and m[1] in GATES:
            gates.append((m[1], [int(i) for i in re.findall(r"\[(\d+)\]", m[2])]))
    return n, gates


def simulate(name, qubits, vector, n):
    """Applies one gate to a state vector, independently of symQV."""
    vector = vector.reshape([2] * n).copy()
    controls, target = qubits[:-1], qubits[-1]
    index = [slice(None)] * n
    for c in controls:
        index[c] = 1
    axis = target - sum(c < target for c in controls)
    part = np.moveaxis(vector[tuple(index)], axis, 0)
    vector[tuple(index)] = np.moveaxis(np.tensordot(MATRICES[name.lstrip("c")], part, 1), 0, axis)
    return vector.reshape(-1)


def symqv_matrix(gate, qubits):
    """The matrix that symQV uses for a gate."""
    names = [q.get_identifier() for q in qubits]
    index = [names.index(a if isinstance(a, str) else a.get_identifier()) for a in gate.arguments]
    if not are_qbits_adjacent(index):
        return swap_transform_non_adjacent_gate(gate.matrix, index, len(qubits))
    return identity_pad_gate(gate.matrix_swapped if are_qbits_reversed(index) else gate.matrix, index, len(qubits))


def main():
    program, mode = sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else ""
    start = time.time()
    if program.startswith("grover/"):
        n, gates = read_gates(HERE / program / "circuit.qasm")
        initial = []
        if mode == "bug":
            gates.pop(next(i for i, g in enumerate(gates) if g[0] == "cz"))
    elif program == "teleport":
        n = 3
        corrections = [("cz", [1, 2]), ("cx", [0, 2])] if mode == "bug" else [("cx", [1, 2]), ("cz", [0, 2])]
        gates = [("cx", [0, 1]), ("h", [0])] + corrections
        initial = [("h", [1]), ("cx", [1, 2])]  # the Bell pair
    else:
        raise SystemExit(f"{program} cannot be written for symQV")

    qubits = Qbits([f"q{i}" for i in range(n)])
    rng = np.random.default_rng(1)
    replaced = set()

    def gate(name, index):
        """symQV's gate if its matrix is right; otherwise the exact matrix as a custom gate."""
        result = GATES[name](*[qubits[i] for i in index])
        vector = rng.normal(size=2 ** n)
        expected = simulate(name, index, vector, n)
        try:
            if np.allclose(np.asarray(symqv_matrix(result, qubits), dtype=complex) @ vector, expected):
                return result
        except Exception:
            pass
        replaced.add((name, tuple(index)))
        matrix = np.stack([simulate(name, index, e, n) for e in np.eye(2 ** n)], 1)
        result = custom_gate(name, list(qubits), matrix)
        assert np.allclose(np.asarray(symqv_matrix(result, qubits), dtype=complex) @ vector, expected)
        return result

    circuit = Circuit(qubits, [gate(*g) for g in gates])
    for i, q in enumerate(qubits):
        if program == "teleport" and i == 0:
            continue  # the unknown input state
        circuit.solver.add(q.alpha.r == 1, q.alpha.i == 0, q.beta.r == 0, q.beta.i == 0)
    if initial:
        circuit.initial_gate_applications = [gate(*g) for g in initial]

    final = Complexes([f"psi_{len(gates)}_{i}" for i in range(2 ** n)])
    small = lambda e: And(e <= TOLERANCE, e >= -TOLERANCE)
    post = []
    if program == "teleport":
        a, b = qubits[0].alpha, qubits[0].beta
        for k in range(4):  # in every branch, the last qubit is proportional to a|0> + b|1>
            x, y = final[2 * k] * b, final[2 * k + 1] * a
            post += [small(x.r - y.r), small(x.i - y.i)]
    else:
        d = int(program.split("/")[1])
        for i in range(2 ** n):  # only |00x>|1>|0..0> may have a nonzero amplitude
            bits = format(i, f"0{n}b")
            if not (bits[:2] == "00" and bits[d] == "1" and "1" not in bits[d + 1:]):
                post += [small(final[i].r), small(final[i].i)]
    if mode != "nospec":
        circuit.solver.add(Not(And(post)))
    print("Gates replaced by exact matrices:", sorted(replaced), flush=True)

    before = time.time()
    answer = circuit.prove(method=Method.state_model)[0]
    end = time.time()
    memory = max(resource.getrusage(w).ru_maxrss for w in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
    print(f"Check: {end - before:.6f}s")
    print(f"Total: {end - start:.6f}s")
    print(f"Memory: {memory // 1024}MB")
    if answer.startswith("unsat"):
        verdict = "UNSAT" if mode == "nospec" else "VALID"
    elif "sat" in answer:
        verdict = "SAT" if mode == "nospec" else "INVALID"
    else:
        raise SystemExit(f"dReal gave no answer: {answer!r}")
    print(f"Result: {verdict}")


main()
