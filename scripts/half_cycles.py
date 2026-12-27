"""Binary minimum growth. Rebuild the ring proof and check exact entrance times."""
from __future__ import annotations

import argparse
from collections import defaultdict
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import half_panels, proof_replay, slow_graph, slow_returns  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/half_cycles.json"
LEAN = ROOT/"results/half_cycles_lean.json"
DATA = ROOT/"formal/HalfData.lean"
TRACES = ROOT/"results/half_cycles.txt"
MODULES = (*slow_returns.MODULES, "SlowRegime", "SlowRate", "HalfCore", "HalfLink", "HalfTriple",
           "HalfRank", "HalfBound", "HalfMove", "HalfStop", "HalfBoard", "HalfRim", "HalfFixed",
           "HalfData", "HalfReturn", "HalfResult")
KEYS = ["Half."+key for key in ("eventual", "alternative", "horizon", "test", "strict", "iffOne", "found",
        "track", "Step.bound", "bounded", "collision", "Data.good", "closed", "collapse")]
KEYS += ["Slow."+key for key in ("three", "Regime.outer", "Regime.strict", "Test.regime",
         "rate", "dichotomy")]
LIMIT = 44


def add(x):
    return x+int(bin(x)[2:][::-1], 2)


def classify(x, cap=128):
    """Direct integer arithmetic. F counts successful pairs before a failure.
    H counts pairs before the first successful four-step test.
    """
    for i in range(cap):
        d = x.bit_length()
        y = add(x)
        if y.bit_length() > d:
            return "F", i
        z = add(y)
        check(z.bit_length() == d+1, "missing compulsory overflow")
        if add(add(z)) == 2*x+3*(1 << (d-1)):
            return "H", i
        x = z
    raise ValueError("trace incomplete")


def direct(d):
    counts = defaultdict(list)
    for c in range(1 << (d-4)):
        n = (1 << (d-1))+4*c
        counts[classify(n)].append(n)
    return {k: (len(v), v[0]) for k, v in counts.items()}


def summary(d, entries, immediate):
    for (kind, i), (n, x) in entries.items():
        check(n > 0 and i >= 0 and x.bit_length() == d and x % 4 == 0 and
              x >> (d-2) == 2, "bad trace")
        check(classify(x) == (kind, i), "incorrect first event")
    if d <= 16:
        check(entries == direct(d), "direct iteration")
    check(entries.get(("H", 0), (0,))[0] == immediate, "four-step count")

    def last(tag):
        levels = [i for k, i in entries if k == tag]
        if not levels:
            return [0, None, None]
        return [sum(entries[tag, i][0] for i in levels), max(levels), entries[tag, max(levels)][1]]

    hits, fails = last("H"), last("F")
    check(hits[0]+fails[0] == 1 << (d-4), "incomplete digit sweep")
    return [d, immediate, *hits, *fails]


def report(text, limit=LIMIT):
    states, edges, stops = slow_graph.concrete(2)
    immediate = slow_graph.counts(edges, stops, limit)
    check(len(states) == 62, "reference graph")
    blocks, groups = [], 0
    for line in text.splitlines():
        if line.startswith("D "):
            _, d, n = line.split()
            m = len(blocks)
            check(int(d) == m+4 and int(n) == 3**(m//2)*(1+m%2), "digit classes")
            groups += int(n)
            blocks.append({})
        else:
            k, i, n, x = line.split()
            check(blocks and k in ("F", "H") and (k, int(i)) not in blocks[-1], "trace key")
            blocks[-1][k, int(i)] = int(n), int(x)
    check(len(blocks) == limit-3, "width limit")
    rows = [summary(d, entries, immediate[d]) for d, entries in enumerate(blocks, 4)]
    data = half_panels.panels()
    check(DATA.read_text() == half_panels.lean(data), "Lean table")
    return dict(certificate=half_panels.census(data), framed_inputs=(1 << (limit-3))-1,
                classes=groups, all_starts_in_regime=sum(row[2] for row in rows),
                columns=["width", "immediate", "regime", "latest_hit", "least_at_latest_hit",
                         "finite_framed", "longest_finite_framed", "least_at_longest_finite"],
                rows=rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    args = ap.parse_args()
    if args.write and not (args.lean or args.search):
        ap.error("--write requires --lean or --search")
    if args.search:
        text = subprocess.check_output([args.native/"half_cycles"], text=True, input=f"4 {LIMIT}\n")
    else:
        text = TRACES.read_text()
    if args.lean and args.write:
        DATA.write_text(half_panels.lean(half_panels.panels()))
    data = report(text)
    if args.write and args.search:
        TRACES.write_text(text)
    else:
        check(text == TRACES.read_text(), "changed trace census")
    store(REPORT, data, args.search and args.write)
    print("Verified", data["certificate"], data["framed_inputs"], "framed inputs", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
