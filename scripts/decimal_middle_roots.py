"""Roots and two generations of decimal ancestors with a free middle.

The prefix is a word of opposite sums starting at 18. Both end digits
are nine. Predecessors have exactly the same width. Count the four
possible carry states in the order (high,low) = 00, 01, 10, 11.
"""
from __future__ import annotations

import argparse
from tempfile import TemporaryDirectory
from collections import Counter
import json
from math import gcd
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_chain as chain, decimal_ancestry as old  # noqa: E402
from scripts import decimal_obstruction as center  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_middle_roots.json"
ENGINE = chain.db.ENGINE/"decimal_middle_roots"
ALPHABET = b"0123456789ABCDEFGHI"+bytes(237)


def literal(q):
    """Try output digits. Solve backwards for the input sum at each cut."""
    check(isinstance(q, bytes) and q and q[0] == 18 and max(q) <= 18, "sum prefix")
    ways = Counter()
    divs = Counter(), Counter()
    paths = [[1, 0, 0, 0], [1, 0, 0, 0]]
    for i, s in enumerate(q):
        ways[min(s+1-int(i == 0), 19-s)] += 1
        u, v = [0]*4, [0]*4
        for j, k, weight, _ in old.edges(s, not i):
            u[k] += paths[0][j]
            v[k] += paths[1][j]*weight
        paths = [u, v]
        if i%17 == 0 or i+1 == len(q):
            for factors, row in zip(divs, paths):
                g = gcd(*row)
                if g > 1:
                    factors[g] += 1
                    for j in range(4):
                        row[j] //= g
    return old.combine(ways), paths, [old.combine(a) for a in divs]


def outer_weights(paths, factors, mask):
    """Both outer weights. The second does not yet include any middle splits."""
    return [sum(a for j, a in enumerate(row) if (mask >> j) & 1)*g
            for row, g in zip(paths, factors, strict=True)]


def counts(prefix, r):
    """All starts, starts with a parent, roots and total parents."""
    check(r >= 0, "negative middle length")
    p, paths, factors = prefix
    a, b = outer_weights(paths, factors, 15)
    e, f = outer_weights(paths, factors, 9)
    j = r//2
    all_y = p*10**r
    if r%2:
        reached, total = a*5*19**j, b*5*100**j
    else:
        reached = a*((19**j-1)//2)+e
        total = b*((100**j-10**j)//2)+f*10**j
    check(0 <= reached <= all_y and total >= reached, "count inconsistency")
    return all_y, reached, all_y-reached, total


def native(q):
    check(isinstance(q, bytes) and q and q[0] == 18 and max(q) <= 18, "sum prefix")
    return subprocess.run([ENGINE], input=q.translate(ALPHABET)+b"\n",
                          stdout=subprocess.PIPE, check=True).stdout.decode("ascii").splitlines()


def compare(q, text):
    check(len(text) == 13 and all(s and s.isascii() and s.isdigit() and
          (len(s) == 1 or s[0] != "0") for s in text),
          "malformed native output")
    p, paths, factors = literal(q)
    a, _ = outer_weights(paths, factors, 15)
    e, _ = outer_weights(paths, factors, 9)
    expected = (p, *paths[0], *paths[1], *factors, p-e, p-a)
    for i, (v, s) in enumerate(zip(expected, text, strict=True)):
        if i in (9, 10) and not any(paths[i-9]):
            check(s != "0", "zero divisor")
            continue  # dividing a zero vector by any positive factor has the same effect
        check(v == old.integer(s), "different count in column "+str(i))
    return p, paths, factors


def record(q, text):
    p, paths, factors = compare(q, text)
    check(all(any(t) for t in paths) and all(len(s) < 500 for s in text[1:9]), "large row")
    a, _ = outer_weights(paths, factors, 15)
    gap = len(text[0])-len(text[9])-len(str(sum(paths[0])))
    check(gap > 0 and a*10**gap < p, "fraction of non-roots")
    keys = ["splits", "profile_factor", "parent_factor", "empty_middle_roots", "uniform_lower"]
    return dict(depth=len(q), sums_sha256=chain.sha256(q).hexdigest(), reduced=paths,
                saving=gap, coefficients={key: old.identify(text[i])
                    for key, i in zip(keys, (0, 9, 10, 11, 12), strict=True)})


DEPTHS = (chain.WIDE_DEPTH, 18_500_000, 20_694_273)
LEAN = ROOT/"results/decimal_middle_roots_lean.json"
MODULES = center.MODULES[:center.MODULES.index("CenterFormula")] + (
    "CenterPositions", "MiddleFlanks", "MiddleRoutes", "MiddleRoots", "MiddleFibre",
)
KEYS = ["DecimalMiddle."+k for k in (
    "root_fibre", "fibre", "same_width", "same_shells", "all_even", "all_odd", "uniform",
    "fixed_count", "balance", "root_exact", "natural_values", "different", "fixed", "recognized",
    "across", "forwards", "parent", "common_image", "size", "distinct", "width", "member",
)] + ["DecimalObstruction."+k for k in ("fixed_cut", "cut_even", "cut_odd", "bit_moves")]


def verify(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, KEYS)
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def by_word(prefix, v):
    """All starts with this middle, those with a parent, and those without."""
    p, paths, factors = prefix
    with_parent = outer_weights(paths, factors, center.scan(v))[0]
    check(with_parent <= p, "invalid number of reached splits")
    return p, with_parent, p-with_parent


def controls(limit=6):
    """Count literal predecessors, grouping every candidate by its flanks."""
    check(2 <= limit <= 6, "control width")
    seen = {}
    for n in range(2, limit+1):
        first, stop = 10**(n-1), 10**n
        # A leading 9 forbids a shorter parent and a trailing 9 forces sum 9.
        parent = Counter()
        for i in range(first, stop, 10):
            x = i+9-i//first
            y = x+int(str(x)[::-1])
            if 9*first <= y < stop:
                check(y%10 == 9 and str(x) != str(x)[::-1], "outer digit")
                parent[y] += 1
        total, by_center, images = Counter(), Counter(), {}
        for y in range(9*first+9, stop, 10):
            word = str(y)
            image = int(word[::-1])+y
            sums = chain.opposite(word.encode("ascii"), n//2)
            for d in range(1, len(sums)+1):
                q = sums[:d]
                if q not in seen:
                    seen[q] = literal(q)
                v = word[d:-d]
                total[q, 0] += 1
                total[q, 1] += int(parent[y] > 0)
                total[q, 2] += int(not parent[y])
                total[q, 3] += parent[y]
                by_center[q, v] += int(parent[y] > 0)
                check(image == images.setdefault((q, v), image), "different next terms")
        for q, v in by_center:
            check(by_word(seen[q], v)[1] == by_center[q, v], "fixed middle count")
        for q in {q for q, _ in by_center}:
            check(counts(seen[q], n-2*len(q)) == tuple(total[q, i] for i in range(4)),
                  "aggregate count")
    # One native process checks every prefix, including rows with no path.
    inp = b"".join(q.translate(ALPHABET)+b"\n" for q in seen)
    data = subprocess.run([ENGINE], input=inp, stdout=subprocess.PIPE, check=True)
    text = data.stdout.decode("ascii").splitlines()
    check(len(text) == 13*len(seen), "control row count")
    for j, q in enumerate(seen):
        check(compare(q, text[13*j:13*j+13]) == seen[q], "native mismatch")
    return len(seen)


def pack(rows):
    source = chain.previous()["first"]
    check(source["reference_digits"] == 2*DEPTHS[-1], "checkpoint width")
    check([r["depth"] for r in rows] == list(DEPTHS), "wrong depths")
    check(rows[0]["sums_sha256"] == json.loads(chain.WIDE.read_text())["sums_sha256"],
          "conditional prefix")
    for r in rows:
        check(len(r["reduced"]) == 2 and all(len(t) == 4 and gcd(*t) == 1 and min(t) >= 0
              for t in r["reduced"]), "normalized rows")
        coef = r["coefficients"]
        check(r["saving"] > 0 and r["saving"] == coef["splits"]["digits"] -
              coef["profile_factor"]["digits"]-len(str(sum(r["reduced"][0]))), "saving")
        for z in coef.values():
            check(z["digits"] > 32 and len(z["first"]) == 32 and z["first"][0] != "0"
                  and z["first"].isascii() and z["first"].isdigit() and len(z["sha256"]) == 64
                  and all(c in "0123456789abcdef" for c in z["sha256"]), "count format")
    return dict(start=source["steps"], width=source["reference_digits"],
                integer_sha256=source["integer_sha256"], cuts=["00", "01", "10", "11"],
                examples=rows)


def long(endpoint):
    source = chain.previous()["first"]
    q = chain.from_endpoint(endpoint, source, DEPTHS[-1])
    check(q.startswith(chain.load_sum_word(wide=True)) and q[:2] == bytes((18, 17)), "profile")
    rows = []
    for k in DEPTHS:
        rows.append(record(q[:k], native(q[:k])))
        print("Checked", k, "opposite sums.", flush=True)
    return pack(rows)


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--long", type=Path, metavar="FILE", help="integer at step 100,000,000")
    arg.add_argument("--lean", action="store_true", help="two-kernel proof replay")
    arg.add_argument("--write", action="store_true")
    opts = arg.parse_args()
    check(not opts.write or opts.lean or opts.long, "select an output")
    print("Checked", controls(), "prefixes through six digits.", flush=True)
    if opts.long:
        store(REPORT, long(opts.long), opts.write)
    else:
        data = json.loads(REPORT.read_text())
        check(data == pack(data["examples"]), "inconsistent summary")
        print("Checked summary structure. Use --long to repeat the large counts.")
    if opts.lean:
        with TemporaryDirectory() as d:
            verify(opts.write, Path(d))


if __name__ == "__main__":
    main()
