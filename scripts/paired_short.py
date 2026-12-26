"""Audit the complete paired censuses for periods four, five and seven."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/paired_short.json"
RANGES = [(4, 17, 100001), (5, 5, 2000000), (7, 5, 100001)]


def parse(text, ranges):
    bounds = {p: (lo, hi) for p, lo, hi in ranges}
    totals, endpoints, hits = {}, [], []
    for line in text.splitlines():
        tag, *fields = line.split()
        if tag == "T":
            p, lo, hi, cases, outer, inner, active, count = map(int, fields)
            check(p not in totals and bounds[p] == (lo, hi), "range")
            check(cases == (hi-lo+1)*(8 if p == 4 else p//2), "incomplete sweep")
            totals[p] = dict(period=p, minimum=lo, maximum=hi, cases=cases,
                             exterior=outer, center=inner, active=active, matches=count)
            continue
        base, bits, c, *args = fields
        b, p = int(base), len(bits)
        lo, hi = bounds[p]
        check(lo <= b <= hi and len(c) == p and set(bits+c) <= set("01") and
              bits[-1] == "1" and bits.count("1") == 2, "protocol")
        if tag == "N":
            w, = map(int, args)
            check(w > 0 and p != 4, "exterior")
            endpoints.append((b, bits, c, w))
        else:
            odd, w, r = map(int, args)
            check(tag == "H" and w > 0 and r >= 0 and odd in (0, 1), "positive row")
            hits.append((b, bits, c, odd, w, r))
    check(set(totals) == set(bounds), "incomplete report")
    for p, stats in totals.items():
        check(stats["matches"] == sum(len(h[1]) == p for h in hits), "hit count")
        if p != 4:
            check(stats["active"] == sum(len(h[1]) == p for h in endpoints), "cut count")
    check(len(set(hits)) == len(hits) and len(set(endpoints)) == len(endpoints), "duplicate")
    return sorted(endpoints), sorted(hits), [totals[p] for p in sorted(totals)]


def normalize(hit):
    b, bits, c, odd, w, r = hit
    if len(bits) == 4:
        if odd:
            c = c[2:]+c[:2]
        if c[-1] == "1":
            c = c.translate(str.maketrans("01", "10"))
        odd = 0
    return b, bits, c, odd, w, r


def compare(primary, audit, ranges=RANGES):
    ends, hits, left = parse(primary, ranges)
    other, verify, right = parse(audit, ranges)
    check(other == ends, "exterior reachability or width")
    check(sorted(map(normalize, hits)) == sorted(map(normalize, verify)),
          "center acceptance, width or radius differs")
    return dict(primary=left, audit=right, odd_period_exteriors=ends, neutral_returns=hits)


def census(primary, audit):
    out = compare(primary, audit)
    hits = out["neutral_returns"]
    previous = json.loads((ROOT / "results/period_four_census.json").read_bytes())
    check(previous["limit"] == 100001, "one-run coverage")
    plain = sorted({r["base"] for r in previous["witnesses"] if r["schedule"] == "0101"})
    check(len(plain) == 25, "one-run input")
    out["equal_digit_period_four"] = plain
    # The binary four-step family and the small-base exclusions
    # are accounted for separately in docs/paired-short.md.
    out["binary_periods"] = [4]
    out["combined_bases"] = {
        p: sorted({b for b, bits, *_ in hits if len(bits) == p} |
                  ({2, *plain} if p == 4 else set()))
        for p, _, _ in RANGES
    }
    return out


def run(binary, ranges):
    request = "".join(f"S {p} {lo} {hi}\n" for p, lo, hi in ranges)
    return subprocess.check_output([binary], input=request, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    left = run(args.bin_dir / "paired_short", RANGES)
    right = run(args.bin_dir / "audit_paired_short", RANGES)
    data = census(left, right)
    store(REPORT, data, args.write)
    for p, bases in data["combined_bases"].items():
        print("Period", p, "through", next(hi for q, _, hi in RANGES if p == q),
              "found", len(bases), "bases")


if __name__ == "__main__":
    main()
