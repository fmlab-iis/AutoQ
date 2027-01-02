#!/bin/bash
# =============================================================================
# Runs QisMC, symQV and AutoQ 2.0 on the CAV27 benchmarks (install them with CAV27_compare_setup.sh).
#   benchmarks/CAV27/compare.csv                    one row per run, appended as soon as it finishes
#   benchmarks/CAV27/logs/<tool>_<program>.log      the complete output of each run
# The aligned table is printed at the end. The numbers of our tool are in table.csv (CAV27_run.sh).
#
# Programs: coin_flip, hhl, teleport, rus and grover for QisMC; teleport and grover for symQV;
#   teleport, rus and grover for AutoQ 2.0. They cannot express the others. Each tool runs
#   grover from n = 3 upward and stops at the first size that it does not finish.
#   precision/   our own family with a wrong specification (_bug), for the tolerances of QisMC;
#                only here our tool runs too (as "autoq")
#   _symbolic    AutoQ 2.0 with the symbolic input of rus instead of a reference qubit
#   _nospec      control runs of symQV without the specification; "sat" is the expected answer
# Columns:
#   result    ✓ proved, ✗ violated, TO timeout, OOM out of memory
#             inv (AutoQ 2.0): the loop invariant was rejected, so nothing was decided
#   fixpoint  QisMC only: strongest postcondition      check  QisMC: inclusion in the postcondition;
#             symQV: encoding and dReal                total  without loading the Python packages
#             AutoQ 2.0 gets its loop invariants from autoq2_encoding.py and has only a total.
#             For autoq, fixpoint is its execution time and check its inclusion time.
#
# Usage:  bash CAV27_compare.sh [qismc] [symqv] [autoq2]      (default: all)
# Env:    TIMEOUT=900 (seconds per run)   MEM_GB=0 (address-space limit in whole GB, 0 = none)
#         QISMC_DIR, SYMQV_DIR, DREAL, AUTOQ2_BIN (other installations)   AUTOQ_BIN=path/to/autoq
# =============================================================================

cd "$(dirname "${BASH_SOURCE[0]}")"
TIMEOUT="${TIMEOUT:-900}"
MEM_GB="${MEM_GB:-0}"
export QISMC_DIR="${QISMC_DIR:-$PWD/tools/qismc}"
export SYMQV_DIR="${SYMQV_DIR:-$PWD/tools/symqv}"
export AUTOQ2_BIN="${AUTOQ2_BIN:-$PWD/tools/autoq2/build/cli/autoq}"
AUTOQ_BIN="${AUTOQ_BIN:-../../build/cli/autoq}"
TOOLS=("$@"); [ $# -eq 0 ] && TOOLS=(qismc symqv autoq2)
export PYTHONUTF8=1
OUT="compare.csv"

for tool in "${TOOLS[@]}"; do
    case "$tool" in
        qismc) python="$QISMC_DIR/.venv/bin/python" ;;
        symqv) python="$SYMQV_DIR/.venv/bin/python" ;;
        autoq2) python="$AUTOQ2_BIN" ;;
        *) echo "Usage: bash CAV27_compare.sh [qismc] [symqv] [autoq2]"; exit 1 ;;
    esac
    [ -x "$python" ] || { echo "[!] $tool is not installed. Run: bash CAV27_compare_setup.sh"; exit 1; }
done

fmt_time() {   # seconds -> 0.7ms / 116ms / 1.2s / 1m12s
    awk -v t="$1" 'BEGIN {
        if (t == "") print "-";
        else if (t < 0.00995) printf "%.1fms", t * 1000;
        else if (t < 0.9995) printf "%dms", t * 1000 + 0.5;
        else if (t < 59.95) printf "%.1fs", t;
        else printf "%dm%ds", int(t / 60), int(t) % 60 }'
}

# run_case TOOL LABEL EXPECTED COMMAND...    sets $result
run_case() {
    local tool="$1" label="$2" expected="$3" log="logs/$1_$2.log" rc verdict fixpoint check total memory
    shift 3
    # timeout kills the whole process group, so dReal does not survive symQV.
    (
        [ "$MEM_GB" != "0" ] && ulimit -v $((MEM_GB * 1024 * 1024))
        exec timeout -k 10 "$TIMEOUT" "$@"
    ) > "$log" 2>&1 &
    running=$!
    wait "$running"; rc=$?
    running=""
    field() { sed -n "s/^$1: \([0-9.]*\)s$/\1/p" "$log" | tail -n 1; }
    fixpoint=$(field Fixpoint); check=$(field Check); total=$(field Total)
    if [ "$tool" = autoq ]; then
        check=$(sed -n 's/^Timing:.* inclusion \([0-9.]*\)s.*/\1/p' "$log")
        fixpoint=$(sed -n 's/^Timing:.* execution \([0-9.]*\)s.*/\1/p' "$log")
        total=$(sed -n 's/^Timing:.* total \([0-9.]*\)s.*/\1/p' "$log")
    fi
    fixpoint=$(fmt_time "$fixpoint"); check=$(fmt_time "$check"); total=$(fmt_time "$total")
    memory=$(sed -n 's/^Memory: //p' "$log" | tail -n 1); memory="${memory:--}"
    verdict=$(sed -n 's/^Result: \([A-Z]*\).*/\1/p' "$log" | tail -n 1)
    case "$verdict" in
        VALID) result="✓" ;;
        INVALID) result="✗" ;;
        SAT|UNSAT) result="${verdict,,}" ;;
        REJECTED) result="inv" ;;
        *)
            if [ "$rc" -eq 124 ]; then
                result="TO"; total=">${TIMEOUT}s"
            # Under MEM_GB, a failed allocation in QisMC shows up as a failed assertion in pybind11.
            elif [ "$rc" -eq 137 ] || grep -qE "bad_alloc|MemoryError|Cannot allocate|out of memory" "$log" \
                 || { [ "$MEM_GB" != "0" ] && grep -q "pybind11.*Assertion" "$log"; }; then
                result="OOM"
            else
                result="error"
                echo "[!] ${tool} ${label}: $(tail -n 1 "$log")" >&2
            fi ;;
    esac
    [ -n "$verdict" ] && [ "$verdict" != "$expected" ] && echo "[!] ${tool} ${label}: expected ${expected}, got ${verdict}" >&2
    echo "${label},${tool},${result},${fixpoint},${check},${total},${memory}" >> "$OUT"
    echo "Processed: ${label} with ${tool} (${result}, ${total})"
}
running=""
trap '[ -n "$running" ] && kill "$running" 2>/dev/null; echo; echo "Interrupted; finished rows are in $OUT."; exit 130' INT TERM

qismc() {
    local label="$1" expected="$2"; shift 2
    LD_LIBRARY_PATH="$QISMC_DIR:${LD_LIBRARY_PATH:-}" \
        run_case qismc "$label" "$expected" "$QISMC_DIR/.venv/bin/python" qismc_encoding.py "$@"
}
symqv() {
    local label="$1" expected="$2"; shift 2
    LD_LIBRARY_PATH="$PWD/tools/dreal/opt/libibex/2.7.4/lib:${LD_LIBRARY_PATH:-}" \
        run_case symqv "$label" "$expected" "$SYMQV_DIR/.venv/bin/python" symqv_encoding.py "$@"
}
autoq2() {
    local label="$1" expected="$2"; shift 2
    run_case autoq2 "$label" "$expected" python3 autoq2_encoding.py "$1" "${2:-circuit.qasm}" "logs/autoq2_$label"
}
grover() {   # grover TOOL
    local dir n
    for dir in grover/*/; do
        n="$(basename "$dir")"
        "$1" "grover_$n" VALID "grover/$n"
        if [[ "$result" != "✓" && "$result" != "✗" ]]; then
            echo "$1 does not finish grover_$n; larger sizes are skipped."
            break
        fi
    done
}

mkdir -p logs
echo "program,tool,result,fixpoint,check,total,memory" > "$OUT"

for tool in "${TOOLS[@]}"; do
    echo "Running ${tool}..."
    echo "================"
    if [ "$tool" = qismc ]; then
        for name in coin_flip hhl teleport rus; do
            qismc "$name" VALID "$name"
            [ -f "$name/buggy.qasm" ] && qismc "${name}_bug" INVALID "$name" buggy.qasm
        done
        grover qismc
        for dir in precision/*/; do
            k="$(basename "$dir")"
            qismc "precision_$k" VALID "precision/$k"
            qismc "precision_${k}_bug" INVALID "precision/$k" buggy.qasm
            [ -x "$AUTOQ_BIN" ] || { echo "[!] $AUTOQ_BIN not found; AutoQ is skipped."; continue; }
            run_case autoq "precision_$k" VALID "$AUTOQ_BIN" aqhl "${dir}pre.hsl" "${dir}circuit.qasm" "${dir}post.hsl" --timing
            run_case autoq "precision_${k}_bug" INVALID "$AUTOQ_BIN" aqhl "${dir}pre.hsl" "${dir}buggy.qasm" "${dir}post.hsl" --timing
        done
    elif [ "$tool" = autoq2 ]; then
        autoq2 teleport VALID teleport
        autoq2 teleport_bug INVALID teleport buggy.qasm
        autoq2 rus VALID rus
        autoq2 rus_bug REJECTED rus buggy.qasm
        autoq2 rus_symbolic VALID rus symbolic
        grover autoq2
    else
        symqv teleport VALID teleport
        symqv teleport_bug INVALID teleport bug
        symqv teleport_nospec SAT teleport nospec
        grover symqv
        symqv grover_03_bug INVALID grover/03 bug
        symqv grover_03_nospec SAT grover/03 nospec
    fi
    echo ""
done

python3 -c "
import csv, sys
rows = list(csv.reader(open(sys.argv[1])))
width = [max(len(r[i]) for r in rows) for i in range(len(rows[0]))]
for r in rows:
    print('  '.join(c.ljust(w) if i < 3 else c.rjust(w) for i, (c, w) in enumerate(zip(r, width))).rstrip())
" "$OUT"
echo ""
echo "Saved to ${PWD}/${OUT}; logs in logs/."
