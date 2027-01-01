#!/bin/bash
# =============================================================================
# CAV27 benchmarks: runs `autoq aqhl --timing` on every case.
#   benchmarks/CAV27/table.csv             one row per case, appended as soon as it finishes
#   benchmarks/CAV27/logs/<label>.log      the complete output of each run
# The aligned table is printed at the end.
#
# Times:  from the "Timing:" line of each log: other + execution + inclusion = total.
#         Without that line (errors, OOM) total is the wall time.
# Result: ✓ proved, ✗ violated, TO timeout, OOM out of memory.
#
# Usage:  bash CAV27_run.sh
# Env:    TIMEOUT=900 (seconds per run)   MEM_GB=0 (address-space limit, 0 = none)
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
export PYTHONUTF8=1   # the result column contains ✓ and ✗
OUT="table.csv"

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

fmt_time() {   # seconds -> 0.7ms / 116ms / 1.2s / 1m12s
    awk -v t="$1" 'BEGIN {
        if (t < 0.00995) printf "%.1fms", t * 1000;
        else if (t < 0.9995) printf "%dms", t * 1000 + 0.5;
        else if (t < 60) printf "%.1fs", t;
        else printf "%dm%ds", int(t / 60), int(t) % 60 }'
}

# run_case LABEL PRE CIRCUIT POST
run_case() {
    local label="$1" pre="$2" circuit="$3" post="$4"
    local qubits kind rc t kb verdict timing expected gates result other execution inclusion total memory
    qubits=$(count_qubits "$circuit")
    read -r kind rc t kb < <(python3 "${SCRIPT_DIR}/measure.py" \
        "$TIMEOUT" "$MEM_GB" "logs/${label}.log" "$AUTOQ_BIN" aqhl "$pre" "$circuit" "$post" --timing)
    verdict=$(grep -oE 'Result: [A-Z]+ \([0-9]+ gates\)' "logs/${label}.log" 2>/dev/null | tail -n 1)
    other="-"; execution="-"; inclusion="-"; total=$(fmt_time "$t")
    timing=$(grep -E '^Timing: ' "logs/${label}.log" 2>/dev/null | tail -n 1)
    if [[ "$timing" =~ other\ ([0-9.]+)s,\ execution\ ([0-9.]+)s,\ inclusion\ ([0-9.]+)s,\ total\ ([0-9.]+)s ]]; then
        other=$(fmt_time "${BASH_REMATCH[1]}"); execution=$(fmt_time "${BASH_REMATCH[2]}")
        inclusion=$(fmt_time "${BASH_REMATCH[3]}"); total=$(fmt_time "${BASH_REMATCH[4]}")
    fi
    expected="VALID"; [[ "$label" == *_bug ]] && expected="INVALID"
    if [ "$kind" = "TO" ]; then
        gates="-"; result="TO"; total=">${TIMEOUT}s"; memory="-"
    elif [ "$kind" = "OOM" ]; then
        gates="-"; result="OOM"; memory="-"
    elif [ -n "$verdict" ]; then
        gates=$(echo "$verdict" | sed -E 's/.*\(([0-9]+) gates\)/\1/')
        verdict=$(echo "$verdict" | sed -E 's/Result: ([A-Z]+).*/\1/')
        case "$verdict" in
            VALID) result="✓" ;;
            INVALID) result="✗" ;;
            *) result=$(echo "$verdict" | tr 'A-Z' 'a-z') ;;
        esac
        [ "$verdict" != "$expected" ] && echo "[!] ${label}: expected ${expected}, got ${verdict}" >&2
        memory="$((kb / 1024))MB"
    else
        gates="-"; result="error"; memory="$((kb / 1024))MB"
        echo "[!] ${label}: $(head -n 1 "logs/${label}.log" 2>/dev/null)" >&2
    fi
    echo "${label},${qubits},${gates},${result},${other},${execution},${inclusion},${total},${memory}" >> "$OUT"
    echo "Processed: ${label} (${result}, ${total})"
}

mkdir -p logs
echo "program,qubits,gates,result,other,execution,inclusion,total,memory" > "$OUT"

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
python3 -c "
import csv, unicodedata, sys
def vw(s):
    return sum(2 if unicodedata.east_asian_width(c) in 'WF' else 1 for c in s)
rows=list(csv.reader(open(sys.argv[1])))
headers=rows[0]
n=len(headers)
w=[max(vw(r[i]) if i<len(r) else 0 for r in rows) for i in range(n)]
right_cols={'qubits','gates','other','execution','inclusion','total','memory'}
center_cols={'result'}
for r in rows:
    parts=[]
    for i in range(n):
        c=r[i] if i<len(r) else ''
        pad=w[i]-vw(c)
        name=headers[i]
        if name in right_cols:
            parts.append(' '*pad+c)
        elif name in center_cols:
            left=pad//2
            parts.append(' '*left+c+' '*(pad-left))
        else:
            parts.append(c+' '*pad)
    print('  '.join(parts))
" "$OUT"

echo ""
echo "Saved to ${BENCHMARK_BASE}/${OUT}; logs in logs/."
