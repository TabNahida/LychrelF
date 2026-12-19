#!/usr/bin/env python3
"""Optional slow reference for cross-checking a native paired-period run."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402
from scripts.certify_paired_periods import REPORT, SCOPE, check, examples  # noqa: E402


def exterior_rows(b, last):
    cases = []
    for p in range(3, last+1):
        top = 2*p//3 if b < 5 else p//2
        for g in range(2, top+1, 2):
            if g*b.bit_length() < p:
                continue
            choices = paired.schedules(b, p, g)
            vertices = edges = 0
            hits = []
            for bits in choices:
                v, e, ends = paired.exterior(b, bits, limit=5000000)
                vertices += v
                edges += e
                for c, w in ends:
                    hits.append({"bits": bits, "carries": c, "width": w})
            cases.append({"base": b, "period": p, "growth": g, "schedules": len(choices),
                          "vertices": vertices, "edges": edges, "neutral": hits})
    return cases


def solve(b, last):
    rows = exterior_rows(b, last)
    for r in rows:
        for entry in r["neutral"]:
            o, c = entry["bits"], entry["carries"]
            centers = []
            for odd in range(2):
                path = []
                full = b == 6 and len(o) == 12
                stats = paired.center_scan(b, o, c, odd, limit=5000000,
                                           exhaust=full, witness=path)
                item = {"odd": odd, "exhaust": full, **stats}
                if path:
                    check(min(stats["caps"]) == len(path)-1, "nonminimal sample")
                    item["example"] = examples(b, o, c, odd, path, entry["width"])
                centers.append(item)
            entry["centers"] = centers
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=int, choices=SCOPE, action="append")
    parser.add_argument("--through", type=int)
    args = parser.parse_args()
    data = json.loads(REPORT.read_text())
    for base in args.base or SCOPE:
        last = SCOPE[base] if args.through is None else args.through
        check(3 <= last <= SCOPE[base], "outside report")
        expected = [r for r in data["rows"] if r["base"] == base and r["period"] <= last]
        check(expected == json.loads(json.dumps(solve(base, last))), "reference mismatch")
        print("Verified base", base, "through", last, flush=True)
