#!/bin/bash
# =============================================================================
# CAV27 benchmarks: TABLE only.
# Reads results.tsv and logs/ written by CAV27_run.sh (runs nothing),
# writes table.csv, prints the aligned table, and with --latex also table.tex.
#
# Usage:  bash CAV27_table.sh [--latex]
# (the timeout shown for TO rows is read from the first line of results.tsv)
# Times:  from the "Timing:" line of each log: other + execution + inclusion = total.
#         Without that line (older logs, errors) total is the wall time in results.tsv.
# Result: ✓ proved, ✗ violated, TO timeout, OOM out of memory.
# =============================================================================

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"
export PYTHONUTF8=1   # the result column contains ✓ and ✗

if [ ! -s results.tsv ]; then
    echo "[!] results.tsv not found or empty. Run: bash CAV27_run.sh"
    exit 1
fi

TIMEOUT=$(sed -n 's/^# timeout=//p' results.tsv)

fmt_time() {   # seconds -> 0.7ms / 116ms / 1.2s / 1m12s
    awk -v t="$1" 'BEGIN {
        if (t < 0.00995) printf "%.1fms", t * 1000;
        else if (t < 0.9995) printf "%dms", t * 1000 + 0.5;
        else if (t < 60) printf "%.1fs", t;
        else printf "%dm%ds", int(t / 60), int(t) % 60 }'
}

OUT="table.csv"
echo "program,qubits,gates,result,other,execution,inclusion,total,memory" > "$OUT"

while IFS=$'\t' read -r label qubits kind rc t kb; do
    [[ "$label" == \#* ]] && continue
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
done < results.tsv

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

if [ "$1" = "--latex" ]; then
    python3 "${SCRIPT_DIR}/csv_to_latex.py" "$OUT" \
        'Results of \texttt{autoq aqhl}: CAV27 programs and the Grover scale-up ($M/N=1/4$, $R=1$).' \
        "tab:cav27" > table.tex
    echo "Wrote table.tex"
fi
