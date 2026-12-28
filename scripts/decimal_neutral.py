"""Exact minimal gaps for four neutral decimal rounds, and three at spacing 12.

Run both temporal directions of the finite search. Reconstruct literal
integers from every reported profile before counting their digit splits.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from math import prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_batch as batch, decimal_lifetime as dl  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_neutral.json"
CASES = ((11, 4, 25), (12, 3, 13), (12, 4, 19))
DIRECTIONS = ("decimal_neutral", "audit_decimal_neutral")


def read_hits(file, p, m):
    """Reject missing phases, partial lines and repeated profiles."""
    by_phase = Counter()
    seen = set()
    phase = 0
    for line in file.read_text().splitlines(keepends=True):
        check(line.endswith("\n"), "incomplete record")
        kind, i, width, *parts = line.split()
        check(int(i) == phase < p and int(width) == m, "unexpected phase or width")
        if kind == "D":
            check(parts == [str(by_phase[phase])], "per-phase count")
            phase += 1
            continue
        check(kind == "F" and len(parts) == 2, "record type")
        word, z = parts
        q = tuple(ord(c)-97 for c in word)
        check(len(q) == m//2 and all(0 <= v <= 18 for v in q), "bad pair sums")
        check(z in "0123456789" and len(z) == 1 if m%2 else z == "-1", "bad center")
        hit = phase, q, z if m%2 else ""
        check(hit not in seen, "duplicate hit")
        seen.add(hit)
        by_phase[phase] += 1
    check(phase == p, "incomplete file")
    return sorted(seen)


def seed(frame, d, q, z):
    high, a, b, low = frame
    check(len(high) == len(low) <= d, "frame length")
    return high + a*(d-len(high)) + dl.sample(q, z) + b*(d-len(low)) + low


def profile(frames, p, r, m, hits):
    d = 58 if p == 11 else 71
    total = 0
    cases = []
    lifetimes = Counter()
    starts = defaultdict(list)
    for i, q, z in hits:
        center = dl.sample(q, z)
        check(q[0] != 9 and len(center) == m, "unstripped minimum")
        length = dl.lifetime(p, i, center)[0]
        check(p*r <= length < p*(r+1), "neutral lifetime")
        lifetimes[length] += 1
        s = seed(frames[i], d, q, z)
        check(s[0] != "0" and len(s) == 2*d+m, "word shape")
        starts[i].append(s)
        x = s
        for t in range(p*r+1):
            check(x != x[::-1], "palindrome")
            if t%p == 0:
                check(x[:d] == s[:d] and x[-d:] == s[-d:], "changed exterior")
            x = str(int(x)+int(x[::-1]))
        count = prod(min(t+1, 19-t) for t in q)
        total += count
        cases.append([i, "".join(dl.ALPHABET[t] for t in q), z, count])
    distinct = sum(len(v) + sum(map(len, rows[:-1]))
                   for seeds in starts.values()
                   for _, _, _, v, rows in [batch.columns(seeds, d, d, r*p)])
    return dict(period=p, rounds=r, depth=d, gap=m, excluded=[m-2, m-1],
                profiles=len(cases), starts=total, steps=r*p*len(cases), distinct=distinct,
                phases=[len(starts[i]) for i in range(p)],
                duration={str(t): n for t, n in sorted(lifetimes.items())}, cases=cases)


def verify(folder, read=False):
    folder.mkdir(parents=True, exist_ok=True)
    systems = {}
    for p in (11, 12):
        frames, data = dl.exterior(p)
        dl.boundary(p)
        systems[p] = [list(frames[i]) for i in range(p)]
        check(data["escape_steps"] < 2*p, "last-pair departure")
    results = []
    for p, r, first in CASES:
        for m in range(first-2, first+1):
            lists = []
            for name in DIRECTIONS:
                file = folder/f"{name}_{p}_{r}_{m}.txt"
                if not read:
                    dl.db.run(name, p, r, m, output=file)
                lists.append(read_hits(file, p, m))
            check(lists[0] == lists[1], "two time directions disagree")
            check(bool(lists[0]) == (m == first), "minimum changed")
            print(p, r, m, len(lists[0]), flush=True)
        results.append(profile(systems[p], p, r, first, lists[0]))
    return dict(frames={str(p): f for p, f in systems.items()}, minima=results)

def programs(report):
    lines = batch.header("DecimalOrbitFrames")
    keys = []
    for entry in report["minima"]:
        p, r = entry["period"], entry["rounds"]
        frames = report["frames"][str(p)]
        bits, carry, _ = dl.SYSTEMS[p]
        h = len(frames[0][0])
        groups = defaultdict(list)
        for i, digits, z, _ in entry["cases"]:
            q = tuple(dl.ALPHABET.index(c) for c in digits)
            groups[i].append(seed(frames[i], h, q, z))
        for i, seeds in sorted(groups.items()):
            name = f"neutral{p}_{r}_{i}"
            ring = []
            for t in range(p):
                j = (i+t)%p
                e, c = int(bits[j]), int(carry[j])
                ring.append(f"⟨{e},{10**e*c},{c},row{p}_{(j+1)%p}⟩")
            row = f"row{p}_{i}"
            lines += [f"def path{name} : List (Action 10) :=",
                      f"  (List.replicate {r} {dl.numeral_list(ring)}).flatten",
                      f"theorem edge{name} : exterior {row} {p} {row} 0 path{name} = true := by",
                      "  decide +kernel", ""]
            columns = batch.columns(seeds, h, h, p*r)
            batch.group(lines, keys, name, row, "edge"+name, columns, p, r, h)
    lines.extend(["end DecimalBatch", ""])
    return {"DecimalNeutral": "\n".join(lines)}, keys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--read", type=Path, help="replay two previously retained result sets")
    group.add_argument("--keep", type=Path, help="retain both result sets")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        data = verify(args.read or args.keep or Path(tmp), bool(args.read))
    store(REPORT, data, args.write)
    if args.lean:
        batch.replay("decimal_neutral", "DecimalOrbitFrames", *programs(data), args.write)


if __name__ == "__main__":
    main()
