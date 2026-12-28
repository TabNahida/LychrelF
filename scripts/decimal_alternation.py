"""Palindrome visit patterns during alternating decimal width gains.

The native census covers all positive starts up to 13 digits. The
separate short automata below account for the gaps at longer widths.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_exterior as cut, decimal_phase, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.seven_exterior import native  # noqa: E402

DATA = ROOT/"results/decimal_alternation.txt"
REPORT = ROOT/"results/decimal_alternation.json"
PROOF = ROOT/"results/decimal_alternation_lean.json"
LIMIT = 13
MODULES = decimal_phase.MODULES[:-1]+(
    "PowerRoots", "ColumnTape", "PalColumns", "DecimalAlternationRules",
    "DecimalAlternationChecks", "DecimalAlternationHistory", "DecimalAlternation")
NAMES = ["DecimalAlternation."+k for k in (
    "classification", "allLengths", "onlyTail", "noFirst", "doubleHit", "samples")]


def visits(x, stop=9):
    mask = 0
    prev = -1
    for p in range(1, stop+1):
        y = str(int(x)+int(x[::-1]))
        g = len(y)-len(x)
        if g == prev:
            break
        prev = g
        mask = 2*mask+int(y == y[::-1])
        x = y
        yield p, g, mask


def language():
    """Finite upper bound. See DecimalAlternationRules.lean for the flags."""
    states = {(e, a, b, 0, 0) for e, a, b in product(range(2), range(1, 19), range(19))}
    for p in range(1, 10):
        nxt = set()
        for i, a, b, d, mask in states:
            for h in (0, 1):
                g, r = divmod(a+(b+h)//10, 10)
                if g != i:
                    continue
                x = a % 10+(1 if g else r)
                y = (b+a//10) % 10+(r if g else (b+h) % 10)
                if d != 4:
                    new = int(a == 16 and b == 9 and h == 0)
                    if d == 2 and a == 14 and b == 12:
                        new = 3
                    nxt.add((1-g, x, y, new, 2*mask))
                if g and a == 11 and b in (0, 11) or not g and max(a, b) < 10 and not h and d != 3:
                    nxt.add((1-g, x, y, 4 if g else (2 if d == 1 else 0), 2*mask+1))
        states = nxt
        yield from sorted({(p, 1-i, m) for i, a, b, d, m in states})


def parse(data):
    groups = defaultdict(dict)
    size = 1
    totals, profiles = Counter(), Counter()
    for row in data.splitlines():
        kind, *fields = row.split()
        n, p, g, *rest = map(int, fields)
        check(n == size <= LIMIT, "width")
        if kind == "D":
            count = 9 if n == 1 else 18*19**(n//2-1)*10**(n % 2)
            check(not rest and p == count == profiles[1] and g == 9*10**(n-1) == totals[1],
                  "digit splits")
            check(all(totals[i] >= totals[i+1] and profiles[i] >= profiles[i+1]
                      for i in range(1, 9)), "alternating totals")
            totals.clear()
            profiles.clear()
            size += 1
            continue
        m, x, population, paths = rest
        key = p, g, m
        check(kind == "M" and len(str(x)) == n and n not in groups[key] and
              key in visits(str(x)) and 0 < paths <= population, "representative")
        groups[key][n] = (str(x), population, paths)
        totals[p] += population
        profiles[p] += paths
    check(size == LIMIT+1 and sorted(groups) == list(language()), "pattern coverage")
    return groups


def landing(bit, q):
    # Necessary and sufficient column conditions, including a doubled center.
    return q in (0, 11) if bit == "1" else q < 10


def jump_census(bits, layers=12):
    """Require a growing palindrome on the final step, retaining exact counts.

    State = cut across all times, and the steps that still satisfy the
    digit conditions. Peel two input digits per layer. Counts use all
    ordered splits. The representative minimizes the high word first.
    """
    p = len(bits)
    root = bytes(6*int(u) for u in bits)

    @cache
    def rows(u, first):
        dst = bytearray(p)
        result = []

        def walk(i, q, q0, mask):
            if i == p:
                result.append((bytes(dst), mask, q0))
                return
            ok = landing(bits[i], q)
            if i+1 == p and not ok:
                return
            mode, a, c = cut.letter(u[i])
            for r, (h, g), high, _ in cut.paired.local(10, mode, (a, c)).get(q, []):
                if first and not high:
                    continue
                dst[i] = cut.pack(mode, h, g)
                walk(i+1, r, q0, 2*mask+ok)

        for q in range(int(first), 19):
            walk(0, q, q, 0)
        return result

    def center(u, word):
        mask = 0
        for i, c in enumerate(u):
            w = len(word)
            ok = all(landing(bits[i], int(a)+int(b)) for a, b in zip(word, word[::-1]))
            mask = 2*mask+ok
            _, a, b = cut.letter(c)
            y = int(word or '0')+int(word[::-1] or '0')+a*10**w+b
            n = w+int(bits[i])
            if not 0 <= y < 10**n:
                return 0
            word = str(y).zfill(n) if n else ""
        return mask

    @cache
    def endings(v):
        return [(z, m) for z in [""]+list("0123456789") if (m := center(v, z)) % 2]

    active = {(root, 2**p-1): ("", "", 1, 1)}
    sizes = []
    answers = {}

    def add(table, key, a, b, count, profiles):
        if key in table:
            x, y, c, t = table[key]
            a, b = min((a, b), (x, y))
            count += c
            profiles += t
        table[key] = a, b, count, profiles

    for k in range(1, layers+1):
        nxt = {}
        for (u, mask), (a, b, c, t) in active.items():
            for v, r, q in rows(u, k == 1):
                high = max(int(k == 1), q-9)
                ways = min(9, q)-high+1
                add(nxt, (v, mask & r), a+str(high), str(q-high)+b, c*ways, t)
        active = nxt
        sizes.append(len(active))
        for (v, mask), (a, b, c, t) in active.items():
            for z, m in endings(v):
                add(answers, (2*k+len(z), m & mask), a+z+b, "", c, t)
    return sizes, {key: (x, c, t) for key, (x, _, c, t) in answers.items()}


def copy_threshold(key, d):
    p, g, m = key
    # g is the final bit, so the number of gains is the following.
    return 2*d+(p+g)//2


def longer(samples, n, key):
    """Find a literal example. This is used only for lower bounds."""
    for x in samples:
        for i in range(len(x)+1):
            for f in "0912345678":
                y = x[:i]+f*(n-len(x))+x[i:]
                if y[0] != "0" and key in visits(y):
                    return y
    raise ValueError(f"missing {key} at {n}")


def verify(data):
    groups = parse(data)
    levels, extension, jumps = {}, {}, []
    for bits in ("10101", "010101"):
        p = len(bits)
        sizes, counts = jump_census(bits)
        levels[bits] = sizes
        for (n, m), stats in sorted(counts.items()):
            x, c, t = stats
            jumps.append([p, n, m, x, c, t])
            check((p, 1, m) in visits(x), "jump example")
        for (q, g, m), values in groups.items():
            if not (q == p and g and m % 2):
                continue
            # An overflowing palindrome has digits at most two. Its
            # double preserves width and is necessarily palindromic.
            other = (q+1, 0, 2*m+1)
            check(groups[other] == values, "forced double")
            for n in range(2, LIMIT+1):
                check(counts.get((n, m)) == values.get(n), "independent census")
            for n in range(LIMIT+1, 26):
                x = counts[n, m][0] if (n, m) in counts else None
                extension[q, 1, m, n] = extension[(*other, n)] = x
    result = []
    for key, row in sorted(groups.items()):
        p, g, m = key
        d = min(row)
        end = copy_threshold(key, d)
        table = {n: x for n, (x, c, t) in row.items() if n < end}
        for n in range(LIMIT+1, end):
            if (*key, n) in extension:
                x = extension[(*key, n)]
                if x is None:
                    continue
            else:
                x = longer([v[0] for v in row.values()], n, key)
            check(len(x) == n and key in visits(x), "length witness")
            table[n] = x
        missing = [n for n in range(1, end) if n not in table]
        check(all(n in row for n in range(end, LIMIT+1)), "copy check")
        result.append(dict(steps=p, last=g, mask=m, least=row[d][0], digits=d, count=row[d][1],
                           profiles=row[d][2], copy_from=end, missing=missing,
                           examples=[table[n] for n in sorted(table)]))
    return dict(limit=LIMIT, data_sha256=sha256(data.encode()).hexdigest(), patterns=result,
                jump_states=levels, jump_counts=jumps)


def example(row, n):
    if n <= 0 or n in row["missing"]:
        raise ValueError("unattainable width")
    if n < row["copy_from"]:
        return next(x for x in row["examples"] if len(x) == n)
    x = row["least"]
    return x+"0"*(n-2*len(x))+x


def prove(write):
    with TemporaryDirectory() as tmp:
        data = proof_replay.verify(Path(tmp), MODULES, NAMES)
    text = "\n".join(data.pop("statements"))
    for term in ["DecimalAlternation.record", "DecimalAlternation.records", "Ordinary.rev",
                 "DecimalPhase.follows"]:
        check(term in text, "exported statement")
    paths = [ROOT/"formal"/(m+".lean") for m in MODULES]
    data["inputs"] = {str(p.relative_to(ROOT)): proof_replay.replay.digest(p) for p in paths}
    data["theorems"] = NAMES
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--example", nargs=4, type=int, metavar=("STEPS", "LAST", "MASK", "WIDTH"))
    args = ap.parse_args()
    if args.write and not (args.native or args.lean):
        ap.error("--write requires --native or --lean")
    data = native(args.bin_dir/"decimal_alternation", (), "", None) if args.native else DATA.read_text()
    report = verify(data)
    if args.write and args.native:
        DATA.write_text(data)
    else:
        check(DATA.read_text() == data, "digit census")
    store(REPORT, report, args.write and args.native)
    if args.example:
        p, g, m, n = args.example
        for row in report["patterns"]:
            if (row["steps"], row["last"], row["mask"]) == (p, g, m):
                try:
                    print(example(row, n))
                except ValueError as e:
                    ap.error(str(e))
                return
        ap.error("no such pattern in the table for lengths 1..9")
    print(len(report["patterns"]), "patterns; all occur at every width from",
          1+max(n for row in report["patterns"] for n in row["missing"]))
    if args.lean:
        prove(args.write)


if __name__ == "__main__":
    main()
