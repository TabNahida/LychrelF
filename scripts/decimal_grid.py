"""Count roots inside a class with fixed decimal observations.

When the outside sum is at least twelve all possible earlier widths
are decided by the outside digits. See docs/decimal-grid.md.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
from math import gcd
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_ancestry as old  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_grid.json"
COLUMNS = ("starts", "images_with_grandparents", "starts_in_supported_profiles",
           "nonroot_starts", "step_minus_one", "root_starts", "starts_in_root_only_profiles",
           "images_without_grandparents")


def sums(word):
    data = word.encode("ascii")
    return bytearray(x+y-96 for x, y in zip(data, data[::-1]))


def digits(q):
    """Literal addition from the units end, with and without an overflow."""
    out = bytearray(len(q)+1)
    c = 0
    for i in range(len(q)-1, -1, -1):
        c, out[i+1] = divmod(q[i]+c, 10)
    out[0] = c
    return out if c else out[1:]


def choices(q, y, i):
    """Ask which multiple of nine keeps all four output digits in range."""
    u = q[i]
    if i == 0 or i%2 or 2*i+3 > len(q) or len(y) == len(q):
        return (u,)
    if u <= 9 and y[i] < 9 and y[i+1] and y[-i-1] and y[-i-2] < 9:
        return u, u+9
    if u >= 9 and y[i] and y[i+1] < 9 and y[-i-1] < 9 and y[-i-2]:
        return u, u-9
    return (u,)


@cache
def possibilities(value, first, mask):
    return sum(1 << j for j in {to for a, to, _, _ in old.edges(value, first)
                                if (mask >> a) & 1})


def weights(profile):
    """Separate products for path counts and counts of supported choices.

    Paths carry true column carries. For existence, propagate the whole
    set of possible carries so that many paths count a profile only once.
    """
    w = len(profile)
    check(w >= 2 and profile[0] >= 12, "outside sum does not settle both widths")
    image = digits(profile)
    divs = [Counter() for _ in range(5)]
    seen, mass = [1, 0, 0, 0], [1, 0, 0, 0]
    support = {1: (1, 1)}
    h = 0
    for i in range(w//2):
        rows = choices(profile, image, i)
        h += len(rows)-1
        width = 0
        after, counts = [0]*4, [0]*4
        following = {}
        for q in rows:
            factor = min(q+int(i > 0), 19-q)
            width += factor
            for a, b, weight, _ in old.edges(q, not i):
                after[b] += seen[a]
                counts[b] += mass[a]*weight
            for mask, (u, v) in support.items():
                out = possibilities(q, not i, mask)
                if out:
                    x, y = following.get(out, (0, 0))
                    following[out] = x+u, y+factor*v
        divs[0][width] += 1
        seen, mass, support = after, counts, following
        if i%19 == 18:
            a = gcd(*(u for u, _ in support.values()))
            b = gcd(*(v for _, v in support.values()))
            if a > 1 or b > 1:
                divs[1][a] += 1
                divs[2][b] += 1
                support = {k: (x//a, y//b) for k, (x, y) in support.items()}
            for d, row in zip(divs[3:], (seen, mass)):
                g = gcd(*row)
                if g > 1:
                    d[g] += 1
                    for j in range(4):
                        row[j] //= g

    def accepts(state):
        high, low = divmod(state, 2)
        if w%2:
            return any(2*d+low == profile[w//2]//2+10*high for d in range(10))
        return high == low

    end = [i for i in range(4) if accepts(i)]
    accepted = [v for mask, v in support.items() if any(mask >> i & 1 for i in end)]
    divs[1][sum(u for u, _ in accepted)] += 1
    divs[2][sum(v for _, v in accepted)] += 1
    divs[3][sum(seen[i] for i in end)] += 1
    divs[4][sum(mass[i] for i in end)] += 1
    return h, divs


def totals(h, divs):
    m, s, w, a, b = map(old.combine, divs)
    check(0 <= s <= a <= w <= m and a <= b and s <= 2**h, "invalid class sizes")
    return m, s, w, a, b, m-a, m-w, 2**h-s



ENGINE = ROOT/"build/native/decimal_grid"
STRIP = ROOT/"build/native/decimal_strip"
FAR = ROOT/"results/decimal_far.json"


def profile(word):
    q = sums(word)
    check(len(word) >= 2 and word.isascii() and word.isdigit() and word[0] != "0", "digits")
    y = digits(q)
    bins = [[0]*19, [0]*19]
    for i in range(1, len(q)//2):
        bins[len(choices(q, y, i))-1][q[i]] += 1
    return [len(word), q[0], int(len(y) > len(q)), *bins[0], *bins[1]]


def parameters(row):
    width, outer, gain = row[:3]
    check(width >= 2 and 1 <= outer <= 18 and gain in (0, 1), "header")
    fixed, moved = row[3:22], row[22:]
    check(len(moved) == len(fixed) == 19 and all(x >= 0 for x in row[3:]), "histograms")
    h = sum(moved)
    check(h+sum(fixed) == width//2-1 and h <= gain*max(0, (width-3)//4), "site counts")
    factors = Counter([min(outer, 19-outer)])
    factors[11] += h
    for q, count in enumerate(fixed):
        factors[min(q+1, 19-q)] += count
    return h, factors


def maximum(width, h):
    check(width >= 2 and 0 <= h <= max(0, (width-3)//4), "infeasible number of switches")
    a = h+1-int(width%4 == 3) if h else 0
    return 9*11**h * 9**a * 10**(width//2-1-h-a)


def witness(width, h):
    maximum(width, h)
    q = [10]+[9]*(width//2-1)+[8]*(width%2)
    for j in range(max(0, (width-3)//4), max(0, (width-3)//4)-h, -1):
        q[2*j] = 1
        q[2*j-1] = q[2*j+1] = 8
    high = [min(9, x) for x in q[:width//2]]
    low = [q[i]-x for i, x in enumerate(high)]
    return "".join(map(str, high+([q[-1]//2] if width%2 else [])+low[::-1]))


def batch(words, engine, size):
    data = subprocess.run([engine], input="\n".join(words)+"\n", stdout=subprocess.PIPE,
                          check=True, text=True).stdout.splitlines()
    check(len(data) == len(words)*size, "wrong native output length")
    return [tuple(map(old.integer, data[i:i+size])) for i in range(0, len(data), size)]


def native_profiles(words):
    data = subprocess.run([STRIP, "--profile", "-"], input="\n".join(words)+"\n",
                          stdout=subprocess.PIPE, check=True, text=True).stdout.splitlines()
    check(len(data) == len(words), "wrong profile count")
    return [list(map(int, line.split())) for line in data]


def compare_counts(word, values, engine, columns):
    """Compare entire integers before shortening anything for the public table."""
    rows = subprocess.run([engine], input=word+"\n", text=True, stdout=subprocess.PIPE,
                          check=True).stdout.splitlines()
    out = {}
    for name, n, row in zip(columns, values, rows, strict=True):
        check(old.integer(row) == n, "different count for "+name)
        out[name] = old.identify(row)
    return out


def sources():
    return [e["orbit"] for e in json.loads(FAR.read_text())["endpoints"]]


def word_at(path):
    with path.open() as src:
        line = src.readline().strip()
        if line.startswith("growth "):
            for line in src:
                pass
            check(line.startswith("last "), "incomplete transcript")
            line = line[5:].strip()
    fingerprint = old.orbit.digest(line)
    match = [r for r in sources() if r["integer_sha256"] == fingerprint]
    check(len(match) == 1 and len(line) == match[0]["digits"], "unknown 196 endpoint")
    return match[0], line


def table(source, row, counts):
    h, _ = parameters(row)
    check(row[0] == source["digits"] and row[1] >= 12 and row[2] == 1, "endpoint profile")
    q = [int(ch, 19) for line in source["sums"] for ch in line]
    fixed_odd = next(i for i, x in enumerate(q) if i%2 and x%2)
    high, low = old.orbit.prefix_step(q)
    odd_image = next(i for i, (a, b) in enumerate(zip(high, low)) if (a+b)%2)
    return dict(time=source["steps"], width=row[0], integer_sha256=source["integer_sha256"],
                outer=row[1], first_fixed_odd=fixed_odd, first_image_odd=odd_image,
                fixed=row[3:22], switchable=row[22:], switches=h, counts=counts)


def verify_table(records):
    for source, record in zip(sources(), records, strict=True):
        row = [record["width"], record["outer"], 1, *record["fixed"], *record["switchable"]]
        check(record == table(source, row, record["counts"]), "incorrect grid data")
        verify_counts(record, COLUMNS)


def verify_counts(record, names):
    counts = record["counts"]
    check(tuple(counts) == names, "incomplete count table")
    for entry in counts.values():
        check(entry["digits"] >= 32 and len(entry["first"]) == 32 and
              int(entry["first"]) >= 10**31 and len(bytes.fromhex(entry["sha256"])) == 32,
              "count fingerprint")
    m, s, u, a, b, roots, pure, isolated = [counts[k]["digits"] for k in COLUMNS]
    check(s <= a <= u <= m and a <= b and roots <= m and pure <= roots,
          "inconsistent cardinalities")
    if "images" in counts:
        check(max(s, isolated) <= counts["images"]["digits"] <= m, "image count")


def audit(source, word):
    row, = native_profiles([word])
    check(row == profile(word), "switch criteria disagree")
    k, factors = parameters(row)
    h, values = weights(sums(word))
    check(k == h and old.combine(values[0]) == old.combine(factors), "wrong class size")
    return table(source, row, compare_counts(word, totals(h, values), ENGINE, COLUMNS))


def endpoints(args, path, compute, validate):
    saved = {} if args.write else {r["time"]: r for r in json.loads(path.read_text())}
    for filename in args.long:
        source, word = word_at(filename)
        row = compute(source, word)
        t = source["steps"]
        if args.write:
            saved[t] = row
        else:
            check(saved[t] == row, "different record")
        print("Verified complete integers at step", t, flush=True)
    records = [saved[k] for k in sorted(saved)]
    check(len(records) == 2, "supply both 196 endpoints when regenerating")
    validate(records)
    store(path, records, args.write)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--long", nargs="+", type=Path, default=[], help="endpoint words or transcripts")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--native", action="store_true", help="check small examples in C++")
    args = parser.parse_args()
    words = []
    for w in range(2, 65):
        for h in range(max(0, (w-3)//4)+1):
            word = witness(w, h)
            k, factors = parameters(profile(word))
            check(h == k and old.combine(factors) == maximum(w, h), "extremal example")
            words.append(word)
    if args.native:
        check(native_profiles(words) == list(map(profile, words)), "native profiles")
    endpoints(args, REPORT, audit, verify_table)
    print("Checked", len(words), "extremal examples and the two stored 196 summaries.")


if __name__ == "__main__":
    main()
