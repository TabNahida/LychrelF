#!/usr/bin/env python3
"""Natural-order rank by sparse column operations and rational bounds."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from fractions import Fraction
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
WORDS = ROOT.parent / "appendix-equality" / "counts.csv"
OUTPUT = ROOT / "natural.csv"


def check(p, message):
    if not p:
        raise ValueError(message)


def intervals(d):
    """All masks strictly between two prescribed starts 0 and d."""
    if d == 24 or d >= 26:
        yield 0
    for first in range(24, d-23):
        if first != 25:
            for rest in intervals(d-first):
                yield (17 | rest) << first


def natural(n):
    """Choose the centre first. Keep the whole high half except offset 0 and 4."""
    if n == 5:
        yield 0
    if n < 29:
        return
    if n != 30:
        yield 0
    for last in range(24, (n-5)//2+1):
        rem = n-5-2*last
        if rem not in (0, 24) and rem < 26:
            continue
        final = (1 if not rem else 17) << last
        for u in intervals(last):
            yield u | final


def rank(words):
    # Each word partitions uniquely into its contributions on the
    # two sides. Use Python's unbounded integers. Pick columns by
    # degree then descending mask, independent of discovery order.
    rows = {}
    places = nnz = 0
    for mask in words:
        places += 1
        nnz += 1 << mask.bit_count()
        x = 0
        while True:
            rows.setdefault(x, []).append(x ^ mask)
            if x == mask:
                break
            x = (x-mask) & mask
    cnt = {k: len(v) for k, v in rows.items()}

    def score(x):
        return cnt[x], -x

    piv = {}
    for u in sorted(rows, key=score):
        t = dict.fromkeys(rows.pop(u), 1)
        check(len(t) == cnt[u], "duplicate")
        while t:
            z = min(t, key=score)
            a = t[z]
            if z not in piv:
                check(abs(a) == 1, "nonunit")
                piv[z] = t
                break
            p = piv[z]
            scale = p[z]*a
            for x, b in p.items():
                v = t.get(x, 0) - scale*b
                if v:
                    t[x] = v
                else:
                    t.pop(x, None)
    return places, len(cnt), nnz, len(piv)


def compute(n, kind):
    if kind == "anchors":
        return rank(intervals(n))
    p, r, e, s = rank(natural(n))
    m = 1 if n == 5 else 2
    return p, r*m, e*m, s*m


# Each label has a marker position and the sets of bits supplied
# by the high and low halves. Order the 18 labels so that a legal
# cross between labels i and j requires i <= j.
def roles():
    labels = [(5, 0, 17 << 5)]
    for j in [8, 9, 10, 11, 0, 1, 2, 3]:
        labels.append((j, 1 << j, 16 << j))
    for j in [0, 1, 2, 3, 8, 9, 10, 11]:
        labels.append((j, 16 << j, 1 << j))
    labels.append((5, 17 << 5, 0))
    bits = {0, *(17 << j for j in range(12))}
    for k in (1, 2):
        check(len({a[k] for a in labels}) == 18, "distinct labels")
    for i, (r, high, low) in enumerate(labels):
        check(not high & low and high | low == 17 << r, "diagonal")
        for _, _, other in labels[:i]:
            check(high & other or high | other not in bits, "triangular")
    return labels


def rate(r):
    # Lower bound from moving the anchored starts inside disjoint bands.
    labels = roles()
    positions = [x[0] for x in labels]
    k = [[r[143+j-i] for j in positions] for i in positions]

    def mul(x):
        return [sum(a*b for a, b in zip(t, x)) for t in k]

    v = mul(mul([1]*18))
    lo = Fraction(105213, 100000)
    check(all(x > 0 and y > x*lo**286 for x, y in zip(v, mul(v))), "lower")
    # Upper bound from the first start reaching distance 155.
    hi = Fraction(106180, 100000)
    z = 1/hi**2
    cost = [1] + [4*r[j] for j in range(1, 155)]
    cross = 4*sum(p*z**i*((z**24 if i+24 >= 155 else 0) +
                          z**max(155-i, 26)/(1-z)) for i, p in enumerate(cost))
    check(cross < 1, "upper")
    # Inclusive rate and positive count rate by the exact generating functions.
    for c, low, high in [(1, 104917, 104918), (2, 107150, 107151)]:
        for b, sign in [(low, 1), (high, -1)]:
            t = Fraction(100000, b)**2
            check(sign*(c*c*(t**24+t**26/(1-t))-1) > 0, "count rate")
    return dict(positive_rank=("1.05213", "1.06180"), inclusive_rank=("1.04917", "1.04918"),
                positive_count=("1.07150", "1.07151"), starts=positions,
                witness=v, join_distance=143, split_distance=155)


def verify(raw):
    keys = ["geometry", "length", "placements", "rows", "nonzeros", "rank"]
    stream = csv.reader(StringIO(raw.decode()))
    check(next(stream) == keys, "columns")
    counts = [tuple(map(int, t)) for t in list(csv.reader(WORDS.read_text().splitlines()))[1:]]
    records = {}
    for kind, width in (("natural", 256), ("anchors", 154)):
        r = {}
        for n in range(1, width+1):
            name, index, *v = next(stream)
            check(name == kind and index == str(n), "sequence")
            data = compute(n, kind)
            check(data == tuple(map(int, v)), f"rank discrepancy {name} {index}")
            if kind == "natural":
                check((n, data[2], data[0]) == counts[n-1], "count cross-check")
            r[n] = data[3]
            if n % 50 == 0:
                print("Checked", kind, n, flush=True)
        records[kind] = r
    check(not list(stream), "extra entry")
    result = rate(records["anchors"])
    result["width_256"] = dict(positive=records["natural"][256], inclusive=counts[255][2])
    return result


def native(compiler):
    with tempfile.TemporaryDirectory() as d:
        obj = Path(d)/"natural"
        flags = (["-O3"] if compiler == "g++" else
                 ["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all"])
        subprocess.run([compiler, "-std=c++20", "-Wall", "-Wextra", "-Werror",
                        *flags, ROOT/"natural.cpp", "-o", obj], check=True)
        return subprocess.check_output([obj])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--write", action="store_true")
    g.add_argument("--saved", action="store_true")
    p.add_argument("--parallel", action="store_true")
    args = p.parse_args()
    if args.saved:
        raw = OUTPUT.read_bytes()
    else:
        with ThreadPoolExecutor(2 if args.parallel else 1) as pool:
            raw, other = pool.map(native, ["g++", "clang++"])
        check(raw == other, "native mismatch")
        print("Both native builds agree", flush=True)
    result = verify(raw)
    # A count-preserving alteration of the rank must be detected.
    bad = raw.replace(b"natural,5,1,1,1,1\n", b"natural,5,1,1,1,0\n")
    try:
        verify(bad)
    except ValueError as e:
        check(str(e) == "rank discrepancy natural 5", "wrong rejection")
    else:
        raise ValueError("modified rank accepted")
    result["rejected"] = "rank discrepancy natural 5"
    result["sha256"] = {a.name: sha256(a.read_bytes()).hexdigest()
                        for a in (WORDS, ROOT/"natural.cpp", Path(__file__))}
    result["sha256"][OUTPUT.name] = sha256(raw).hexdigest()
    output = ROOT/"natural.json"
    if args.write:
        OUTPUT.write_bytes(raw)
        output.write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
    check(OUTPUT.read_bytes() == raw and json.loads(output.read_text()) ==
          json.loads(json.dumps(result)), "saved result")
    print("Verified 256 decimal middle ranks, 154 anchored ranks and the growth intervals")


if __name__ == "__main__":
    main()
