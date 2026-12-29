#!/usr/bin/env python3
"""csv_to_latex.py table.csv CAPTION LABEL : print the results table as a booktabs tabular."""
import csv, sys

path, caption, label = sys.argv[1], sys.argv[2], sys.argv[3]
rows = list(csv.reader(open(path)))
esc = lambda s: s.replace("_", r"\_").replace(">", "$>$")
print(r"\begin{table}[t]\centering\small")
print(r"\caption{" + caption + "}\\label{" + label + "}")
print(r"\begin{tabular}{lrrcrr}\toprule")
print(r"Program & $q$ & $G$ & Result & Time & Memory \\ \midrule")
prev = None
for r in rows[1:]:
    is_grover = r[0].startswith("grover_")
    if prev is not None and is_grover != prev:
        print(r"\midrule")
    prev = is_grover
    print(" & ".join(esc(c) if c else "--" for c in r) + r" \\")
print(r"\bottomrule\end{tabular}\end{table}")
