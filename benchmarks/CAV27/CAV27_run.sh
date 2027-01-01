#!/bin/bash
# =============================================================================
# CAV27 benchmarks: EXECUTION only.
# Runs `autoq aqhl --timing` on every case and records raw measurements.
#   benchmarks/CAV27/results.tsv           label  qubits  status  rc  seconds  maxrss_kb
#   benchmarks/CAV27/logs/<label>.log      the complete output of each run
# Build the table afterwards with:  bash CAV27_table.sh [--latex]
#
# Usage:  bash CAV27_run.sh
# Env:    TIMEOUT=900 (seconds per run, the only place it is set)   MEM_GB=0 (address-space limit, 0 = none)
#         CAV27_CASES="coin_flip hhl teleport rus"  (programs before grover)
#         AUTOQ_BIN=path/to/autoq
# =============================================================================

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BENCHMARK_BASE="$SCRIPT_DIR"                      # benchmarks/CAV27
REPO_ROOT="$(dirname "$(dirname "$BENCHMARK_BASE")")"
AUTOQ_BIN="${AUTOQ_BIN:-${REPO_ROOT}/build/cli/autoq}"
TIMEOUT="${TIMEOUT:-900}"
MEM_GB="${MEM_GB:-0}"
FIXED=(${CAV27_CASES:-coin_flip hhl teleport rus})

cd "$BENCHMARK_BASE"

if [ ! -f "$AUTOQ_BIN" ]; then
    echo "[!] Binary not found. Running: make release"
    make -C "$REPO_ROOT" release || { echo "[!] Build failed."; exit 1; }
    [ -f "$AUTOQ_BIN" ] || { echo "[!] Binary still not found at $AUTOQ_BIN"; exit 1; }
fi
if ! "$AUTOQ_BIN" aqhl --help 2>/dev/null | grep -q -- "--timing"; then
    echo "[!] $AUTOQ_BIN has no \`aqhl --timing\`. Rebuild it: make -C $REPO_ROOT release"
    exit 1
fi
echo "[✓] $AUTOQ_BIN"

count_qubits() {
    awk '{ sub(/\/\/.*/, "") }
         /^[ \t]*qubit[ \t]*\[/ { match($0, /\[[0-9]+\]/); s += substr($0, RSTART+1, RLENGTH-2) }
         /^[ \t]*qubit[ \t]+[A-Za-z_]/ { s += 1 }
         /^[ \t]*qreg/ { match($0, /\[[0-9]+\]/); s += substr($0, RSTART+1, RLENGTH-2) }
         END { print s + 0 }' "$1"
}

# run_case LABEL PRE CIRCUIT POST
run_case() {
    local label="$1" pre="$2" circuit="$3" post="$4"
    local qubits kind rc t kb
    qubits=$(count_qubits "$circuit")
    read -r kind rc t kb < <(python3 "${SCRIPT_DIR}/measure.py" \
        "$TIMEOUT" "$MEM_GB" "logs/${label}.log" "$AUTOQ_BIN" aqhl "$pre" "$circuit" "$post" --timing)
    printf "%s\t%s\t%s\t%s\t%s\t%s\n" "$label" "$qubits" "$kind" "$rc" "$t" "$kb" >> results.tsv
    echo "Processed: ${label} (${kind}, ${t}s)"
}

mkdir -p logs
printf "# timeout=%s\n" "$TIMEOUT" > results.tsv

echo "Running CAV27 programs..."
echo "========================="
for NAME in "${FIXED[@]}"; do
    DIR="${BENCHMARK_BASE}/${NAME}"
    if [ ! -f "${DIR}/pre.hsl" ]; then
        echo "${NAME} => Error: missing files"; continue
    fi
    run_case "$NAME" "${DIR}/pre.hsl" "${DIR}/circuit.qasm" "${DIR}/post.hsl"
    if [ -f "${DIR}/buggy.qasm" ]; then
        run_case "${NAME}_bug" "${DIR}/pre.hsl" "${DIR}/buggy.qasm" "${DIR}/post.hsl"
    fi
done

echo ""
echo "Running Grover scale-up..."
echo "=========================="
for DIR in $(ls -d "${BENCHMARK_BASE}"/grover/*/ 2>/dev/null | sort -V); do
    N="$(basename "$DIR")"
    [ -f "${DIR}pre.hsl" ] || continue
    run_case "grover_${N}" "${DIR}pre.hsl" "${DIR}circuit.qasm" "${DIR}post.hsl"
done

echo ""
echo "Execution completed. Raw results in results.tsv, logs in logs/."
