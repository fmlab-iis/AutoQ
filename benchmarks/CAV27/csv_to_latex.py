#!/usr/bin/env python3
"""csv_to_latex.py table.csv CAPTION LABEL : print the results table as a booktabs tabular
(needs \\usepackage{booktabs,pifont})."""
import csv, sys

path, caption, label = sys.argv[1], sys.argv[2], sys.argv[3]
rows = list(csv.reader(open(path)))
esc = lambda s: s.replace("_", r"\_").replace(">", "$>$").replace("✓", r"\ding{51}").replace("✗", r"\ding{55}")
print(r"\begin{table}[t]\centering\small")
print(r"\caption{" + caption + "}\\label{" + label + "}")
print(r"\begin{tabular}{lrrcrrrrr}\toprule")
print(r"Program & $q$ & $G$ & Result & Other & Execution & Inclusion & Total & Memory \\ \midrule")
prev = None
for r in rows[1:]:
    is_grover = r[0].startswith("grover_")
    if prev is not None and is_grover != prev:
        print(r"\midrule")
    prev = is_grover
    print(" & ".join(esc(c) if c else "--" for c in r) + r" \\")
print(r"\bottomrule\end{tabular}\end{table}")
