"""Zeros sufficient to copy both entire 196 blocks through a long prefix.

Supply raw transcripts retained by decimal_orbit.py --long --keep DIR.
The optional CUDA calculation uses no pruning by recent history.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import copy_budget as cb, decimal_orbit as orbit  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/decimal_copy.json"
PAIRS = (3, 4, 5)


def table(word):
    check(len(word) >= 4 and word[0] != "0" and word.isascii() and word.isdigit(),
          "two opposite sums required")
    r, v, left, right = cb.partitions()
    prices, _ = cb.prices(left, right)
    q = tuple(int(word[i])+int(word[-1-i]) for i in range(2))
    row = r[cb.index(q, True)]
    raw = bytes(prices[cb.M*row+j] for j in v)
    check(max(raw)-min(raw) <= 5, "terminal range")
    return q, raw


def forward(bits, prices):
    """Keep the most costly prefix reaching each triple. Exact in this relaxation."""
    active = {q: 0 for q in product(range(19), repeat=3)}
    cache = {}
    for e in map(int, bits):
        nxt = {}
        for q, d in active.items():
            if (q, e) not in cache:
                cache[q, e] = [cb.image(q, b, e) for b in (0, 1)]
            for r, cost in cache[q, e]:
                nxt[r] = max(nxt.get(r, -1), d+cost)
        active = nxt
    end = max(5*d+prices[cb.index(q, False)] for q, d in active.items())
    return len(bits), max(active.values()), end-3*len(bits)


def solve(k, path, prices, window=7, cuda=False):
    args = ("cuda_copy", k, path, prices) if cuda else ("decimal_copy", k, path, prices, window)
    return tuple(map(int, orbit.db.run(*args).split()))


def controls(work, cuda=False):
    check(cb.upper() == json.loads(cb.REPORT.read_text())["upper"], "price certificate")
    path, cost = work/"history", work/"prices"
    samples = ["0", "1", "0110110", "1010010000100", "0110"*32, "10"*65+"0"]
    for i, bits in enumerate(samples):
        path.write_text("growth "+bits+"\n")
        raw = bytes((j*13+j//7+i)%6+i for j in range(19**3))
        cost.write_bytes(raw)
        expected = forward(bits, raw)
        for window in (0, 3, 7):
            check(solve(3, path, cost, window) == expected, "forward and backward disagree")
        if cuda:
            check(solve(3, path, cost, cuda=True) == expected, "CUDA disagrees")
    if cuda:
        for k in (4, 5):
            check(solve(k, path, cost, 1) == solve(k, path, cost, cuda=True), "wider block")
    return len(samples)


def record(rec, k, row):
    t, d, c = row
    check(t == rec["steps"] and rec["digits"]-3 <= d <= (3*t+7)//5 and
          0 <= 3*t+c-5*d <= 10 and c <= 7, "inconsistent bound")
    return dict(pairs=k, zeros=d, correction=c)


def verify(source, work, cuda=False, run=solve):
    records = json.loads(orbit.REPORT.read_text())["trajectories"]
    results = []
    for rec, t in zip(records, orbit.LENGTHS, strict=True):
        path = source/f"decimal_orbit-{t}.txt"
        transcript = path.read_text()
        check(orbit.report(transcript, t) == rec, "orbit record")
        word = orbit.parse(transcript, t)[2]
        sums, raw = table(word)
        cost = work/f"prices-{t}"
        cost.write_bytes(raw)
        entries = []
        for k in PAIRS:
            row = run(k, path, cost)
            if cuda:
                check(row == run(k, path, cost, cuda=True), "CUDA disagrees")
            entries.append(record(rec, k, row))
        check(all(a["zeros"] >= b["zeros"] and a["correction"] >= b["correction"]
                  for a, b in zip(entries, entries[1:])), "wider blocks must refine the bound")
        results.append(dict(steps=t, growth_sha256=rec["growth_sha256"], end_sums=list(sums),
                            prices_sha256=sha256(raw).hexdigest(), universal_196=(3*t+7)//5,
                            bounds=entries))
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--long", type=Path, help="directory of verified 196 transcripts")
    p.add_argument("--write", action="store_true")
    p.add_argument("--cuda", action="store_true")
    args = p.parse_args()
    with TemporaryDirectory() as folder:
        work = Path(folder)
        print("Forward schedules checked", controls(work, args.cuda), flush=True)
        if args.long:
            results = verify(args.long, work, args.cuda)
            store(REPORT, results, args.write)
            for row in results:
                print(row["steps"], row["bounds"][-1])


if __name__ == "__main__":
    main()
