"""Success counts per method x N, merged over several tammes-benchmark/1 files."""
import json
import statistics as st
import sys

rows = []
for p in sys.argv[1:]:
    rows += json.load(open(p))["summary"]
ns = sorted({r["n"] for r in rows})
ms = list(dict.fromkeys(r["method"] for r in rows))
print("| method | " + " | ".join(str(n) for n in ns) + " | total | median s→best (per N) |")
print("|---|" + "---|" * (len(ns) + 2))
for m in ms:
    rs = {r["n"]: r for r in rows if r["method"] == m}
    if set(rs) != set(ns):
        continue
    cnt = [round(rs[n]["success_rate"] * rs[n]["runs"]) for n in ns]
    t = [rs[n].get("median_time_to_best") for n in ns]
    print(f"| {m} | " + " | ".join(map(str, cnt)) + f" | {sum(cnt)} | " +
          " ".join("-" if x is None else f"{x:.1f}" for x in t) + " |")
