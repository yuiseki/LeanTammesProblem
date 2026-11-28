"""Summarise a global-stage JSONL file: mean/best gap to record (deg) and time per variant and N."""
import json, sys
from collections import defaultdict
import numpy as np
R = defaultdict(list)
for f in sys.argv[1:]:
    for l in open(f):
        r = json.loads(l); R[(r["variant"], r["n"])].append(r)
ns = sorted({k[1] for k in R}); vs = sorted({k[0] for k in R}, key=lambda v: list(dict.fromkeys(k[0] for k in R)).index(v))
print("| variant | " + " | ".join(f"N={n} mean gap / best gap / s" for n in ns) + " |")
print("| --- |" + " --- |" * len(ns))
for v in vs:
    cells = []
    for n in ns:
        rs = R.get((v, n), [])
        if not rs: cells.append(""); continue
        g = np.array([(r["best_known"] - r["deg"]) if r["best_known"] else -r["deg"] for r in rs])
        cells.append(f"{g.mean():.4f} / {g.min():.4f} / {np.mean([r['time'] for r in rs]):.1f} (k={len(rs)})")
    print(f"| {v} | " + " | ".join(cells) + " |")
