#!/usr/bin/env python3
"""Checks one CAV27 triple with QisMC (run by CAV27_compare.sh).

usage: qismc_encoding.py PROGRAM [CIRCUIT]
  PROGRAM  coin_flip, hhl, teleport, rus, grover/NN or precision/NN (a folder next to this file)
  CIRCUIT  circuit.qasm (default) or buggy.qasm
env:   QISMC_DIR  the QisMC artifact (default: tools/qismc)

The circuit is read from our OpenQASM file. QisMC has no crx and cry, so they are replaced
by exact standard decompositions. QisMC cannot read .hsl files, so the pre- and postconditions
are written below by hand and must be kept equal to pre.hsl and post.hsl. The verdict is the
inclusion of QisMC's strongest-postcondition fixpoint in the postcondition, at every reachable
final location. It uses QisMC's own subspace functions, not NuSMV.
"""
import itertools
import os
import re
import resource
import sys
import time
from math import pi, sqrt  # noqa: F401  (pi is used by the angles in the QASM files)
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(Path(os.environ.get("QISMC_DIR", HERE / "tools/qismc")) / "python_pkg"))
import pyqreach
from parse_qiskit import _add_location, parse_qiskit_cir
from qctl import (_subspace_subset, amplitude_state, leaf_locations, quantum_state,
                  set_initial_operation, set_initial_state, span_qops)
from qiskit import QuantumCircuit


def read_circuit(path):
    """Translates the OpenQASM 3 subset used in benchmarks/CAV27 into a Qiskit circuit."""
    source = re.sub(r"//[^\n]*", "", path.read_text())
    offset, qubits = {}, 0
    for size, name in re.findall(r"qubit\[(\d+)\]\s*(\w+)", source):
        offset[name] = qubits
        qubits += int(size)
    bits = sum(int(size) for size in re.findall(r"(?<!qu)bit\[(\d+)\]\s*\w+", source))
    circuit = QuantumCircuit(qubits, bits)
    tokens = [t.strip() for t in re.findall(r"[^;{}]+|[{}]", source) if t.strip()]
    position = 0

    def qubit(text):
        m = re.fullmatch(r"(\w+)\[(\d+)\]", text.strip())
        return offset[m[1]] + int(m[2])

    def statement(text):
        if re.match(r"(OPENQASM|include|qubit|bit)\b", text):
            return
        if m := re.fullmatch(r"\w+\[(\d+)\]\s*=\s*measure\s+(.*)", text):
            circuit.measure(qubit(m[2]), int(m[1]))
            return
        m = re.fullmatch(r"(\w+)(?:\((.*?)\))?\s+(.*)", text)
        gate, angle, operands = m[1], m[2], [qubit(x) for x in m[3].split(",")]
        if angle is None:
            getattr(circuit, gate)(*operands)
            return
        if gate not in ("crx", "cry"):
            raise SystemExit(f"unsupported gate {gate}")
        theta = eval(angle)
        control, target = operands
        rotation = circuit.ry if gate == "cry" else circuit.rz
        if gate == "crx":
            circuit.h(target)
        rotation(theta / 2, target)
        circuit.cx(control, target)
        rotation(-theta / 2, target)
        circuit.cx(control, target)
        if gate == "crx":
            circuit.h(target)

    def block():
        nonlocal position
        while position < len(tokens) and tokens[position] != "}":
            token = tokens[position]
            m = re.fullmatch(r"(while|if)\s*\(\s*(!?)\s*\w+\[(\d+)\]\s*\)", token)
            if m:
                position += 2  # the header and "{"
                builder = circuit.while_loop if m[1] == "while" else circuit.if_test
                with builder((circuit.clbits[int(m[3])], 0 if m[2] else 1)):
                    block()
            else:
                statement(token)
            position += 1

    block()
    return circuit


def span(*states):
    return span_qops([amplitude_state(s) if isinstance(s, dict) else quantum_state(s) for s in states])


def strings(n):
    return ["".join(b) for b in itertools.product("01", repeat=n)]


def main():
    program = sys.argv[1]
    circuit = read_circuit(HERE / program / (sys.argv[2] if len(sys.argv) > 2 else "circuit.qasm"))
    n = circuit.num_qubits
    family, _, size = program.partition("/")
    ts = pyqreach.TransitionSystem()
    start = time.time()

    if family == "precision":
        # The postcondition |+..+>|0..0> is the image of |0..0> under k Hadamard gates.
        # QisMC computes it in the same transition system.
        parse_qiskit_cir(circuit, n, ts)
        leaves = leaf_locations(ts)
        other = _add_location(ts, n, "P", terms=["0"])
        hadamards = QuantumCircuit(n, circuit.num_clbits)
        for i in range(int(size)):
            hadamards.h(i)
        final = list(parse_qiskit_cir(hadamards, n, ts, startNodes=[other]))[0]
        set_initial_state(ts, "0" * n)
        set_initial_state(ts, "0" * n, loc=other)
    else:
        if family == "coin_flip":
            pre = span(*strings(2))
            post = span({"10": 1 + 0j, "11": -1 + 0j})
        elif family == "hhl":
            pre = span(*strings(4))
            post = span({"0001": 1 + 0j, "1001": 3 + 0j})
        elif family in ("rus", "teleport"):
            # A reference qubit r is appended. By linearity, the input |0>|0>_r + |1>|1>_r
            # stands for a|0> + b|1> with all a and b.
            n += 1
            extended = QuantumCircuit(n, circuit.num_clbits)
            extended.compose(circuit, range(n - 1), range(circuit.num_clbits), inplace=True)
            circuit = extended
            if family == "rus":
                pre = span({"000": 1 + 0j, "011": 1 + 0j})
                post = span({"000": 1 + 0j, "010": 1j * sqrt(2), "001": 1j * sqrt(2), "011": 1 + 0j})
            else:
                pre = span({"0000": 1 + 0j, "0110": 1 + 0j, "1001": 1 + 0j, "1111": 1 + 0j})
                post = span(*[{x + "00": 1 + 0j, x + "11": 1 + 0j} for x in strings(2)])
        elif family == "grover":
            k = int(size)
            pre = span("0" * n)
            post = span(*["00" + x + "1" + "0" * (n - k - 1) for x in strings(k - 2)])
        else:
            raise SystemExit(f"unknown program {program}")
        parse_qiskit_cir(circuit, n, ts)
        set_initial_operation(ts, pre)
        leaves = leaf_locations(ts)

    before = time.time()
    ts.computingFixedPointPost()
    print(f"Fixpoint: {time.time() - before:.6f}s", flush=True)  # printed even if the check times out
    if family == "precision":
        post = ts.Locations[final].lowerBound
    before = time.time()
    reachable = [l for l in leaves if ts.printDims(l)[1] > 0]
    if not reachable:
        raise SystemExit("no reachable final location: the check would be vacuous")
    holds = all(_subspace_subset(ts, ts.Locations[l].lowerBound, post, scratch_loc=l) for l in reachable)
    end = time.time()
    print(f"Check: {end - before:.6f}s")
    print(f"Total: {end - start:.6f}s")
    print(f"Memory: {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024}MB")
    print(f"Result: {'VALID' if holds else 'INVALID'}")


main()
