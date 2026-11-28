"""Print a compact method x N grid from a tammes-benchmark/1 JSON file.
Cell: success rate / mean per-local-start hit rate / median sweeps to best known / median seconds to best known / gap of best run (deg)."""
import json
import sys

d = json.load(open(sys.argv[1]))
rows = d["summary"]
ms = d["methods"] if len(sys.argv) < 3 else sys.argv[2].split(",")
f = lambda v, fmt: "-" if v is None else format(v, fmt)
print("| N | " + " | ".join(ms) + " |")
print("|---|" + "---|" * len(ms))
for n in sorted({r["n"] for r in rows}):
    cells = []
    for m in ms:
        r = [x for x in rows if x["n"] == n and x["method"] == m]
        if not r:
            cells.append("")
            continue
        r = r[0]
        g = r["gap_best_deg"]
        cells.append(f"{f(r['success_rate'], '.1f')} / {f(r['mean_p_hit_local'], '.3f')} / "
                     f"{f(r['median_sweeps_to_best'], '.0f')} / {f(r.get('median_time_to_best'), '.2f')}s / "
                     f"{f(None if g is None else max(g, 0), '.1e')}")
    print(f"| {n} | " + " | ".join(cells) + " |")
