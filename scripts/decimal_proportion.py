"""How many decimal predecessors have a predecessor of their own?

Group positive predecessors by opposite sums and the remaining middle.
The C++ check uses only actual additions. The separate Python check
uses carry paths, exact split counts and a second direct control.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_middle_roots as prior, decimal_parents as parents  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ENGINE = prior.ENGINE.with_name("decimal_proportion")
REPORT = ROOT/"results/decimal_proportion.json"
LEAN = ROOT/"results/decimal_proportion_lean.json"
MODULES = prior.MODULES + (
    "ShareStep", "ShareEdges", "ShareVisits", "ShareLimits", "ShareSplits", "ShareArrival",
    "ShareFamily", "ShareBound", "ShareSharp", "ShareMaximum", "ShareMixed", "ShareWidths",
    "ShareGlobal", "ShareLower",
)
KEYS = ["DecimalShare."+k for k in (
    "global_bound", "global_lower", "whole", "whole_nonroots", "mixing", "two_sizes",
    "strict_size", "maximum", "size_bound", "sharp", "six", "two_twos", "exception_bound",
    "family_lower", "exact_nonroots", "family_member", "family_size", "criterion", "short_at",
    "flat_bound", "bound", "advance", "branch", "next_row", "possible", "preserve",
    "different_high", "double_row", "mod11",
)]


def verify(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, KEYS)
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def fib(n):
    x, y = 0, 1
    for _ in range(n):
        x, y = y, x+y
    return x


def splits(q, first):
    return min(q+1-int(first), 19-q)


def combine(a, q, first):
    p, b, j = a
    c = splits(q, first)
    return p*c, b+(c == 2), j+(c >= 3)


def info(sums):
    check(sums and sums[0] and all(0 <= a <= 18 for a in sums), "invalid sum word")
    data = 1, 0, 0
    for i, a in enumerate(sums):
        data = combine(data, a, i == 0)
    p, b, j = data
    check(p >= 2**b*3**j and 2**j*fib(b+2) <= fib((p-1).bit_length()+2), "split inequality")
    return data


@cache
def edge(s, x, y):
    """Given two output digits and the outer state, recover the next cut."""
    if s < 0:
        return -1
    heads = {t for u, t, _, p in prior.old.edges(x+y)
             if u == s and p+t//2 == 10*(s//2)+x}
    check(len(heads) <= 1, "ambiguous output digits")
    return next(iter(heads), -1)


def fixed(sums, word):
    """Total, equal width, shorter width, intersection, distinct exceptions."""
    total, b, j = info(sums)
    center = prior.center.scan(word)
    states = Counter()
    for x in range(1, 10):
        y = sums[0]-x
        if 0 <= y <= 9:
            flat = edge(0, x, y) if sums[0] != 1 else -1
            states[flat, 2 if x == 1 else -1, y] += 1
    for q in sums[1:]:
        new = Counter()
        for (u, v, last), n in states.items():
            for x in range(max(0, q-9), min(9, q)+1):
                y = q-x
                a, c = edge(u, x, y), edge(v, x, last)
                if a != -1 or c != -1:
                    new[a, c, y] += n
        states = new
    short = [prior.center.scan(word+str(y)) for y in range(10)]
    f = g = both = 0
    for (u, v, y), n in states.items():
        a = u >= 0 and (center >> u & 1)
        c = v >= 0 and (short[y] >> v & 1)
        f += a*n
        g += c*n
        both += (a and c)*n
    count = f+g-both
    check(count <= 2**j*fib(b+2), "counterexample to proportion bound")
    return total, f, g, both, count


def columns():
    """Group all legal shorter-input transitions by residue and high bit."""
    rows = defaultdict(set)
    for y, s, q in product(range(10), range(4), range(19)):
        r = (y+s//2-s%2)%11
        successors = set()
        for x in range(max(0, q-9), min(9, q)+1):
            t = edge(s, x, y)
            if t < 0:
                continue
            new_r = (q-x+t//2-t%2)%11
            check((r+new_r)%11 == q%11, "wrong residue")
            check(t//2 not in successors, "ambiguous high bit")
            successors.add(t//2)
            rows[q, r, s//2].add(t//2)
    for q, r in product(range(19), range(11)):
        a, d = rows[q, r, 0], rows[q, r, 1]
        if q in (0, 18):
            check(max(len(a), len(d)) <= 1 and a.isdisjoint(d), "inactive pair")
        if q in (1, 17):
            check(len(a)+len(d) <= 3, "binary pair")
        if len(a) == 2 and q in (1, 17):
            check(r == (0 if q == 1 else 8), "lower row")
        if len(d) == 2 and q in (1, 17):
            check(r == (1 if q == 1 else 9), "higher row")


def profiles(n):
    """Generate (image, multiplicity) directly from sums, without carries."""
    if n == 1:
        yield from ((2*i, 1) for i in range(1, 10))
        return
    def grow(k, value, factor):
        if k == n//2:
            if n%2:
                for x in range(10):
                    yield value+2*x*10**k, factor
            else:
                yield value, factor
            return
        wt = 10**k+10**(n-k-1)
        for s in range(int(k == 0), 19):
            yield from grow(k+1, value+wt*s, factor*splits(s, not k))
    yield from grow(0, 0, 1)


def family_sizes(n, d):
    """Numbers of groups, all integers, palindromes, largest group."""
    r = n-2*d
    out = {(0, 0): [1, 1, 1, 1]}
    for i in range(d):
        t = defaultdict(lambda: [0]*4)
        for (b, j), (c, p, a, maximum) in out.items():
            for q in range(int(i == 0), 19):
                u, v, w = combine((1, b, j), q, not i)
                z = t[v, w]
                z[0] += c
                z[1] += p*u
                z[2] += (q%2 == 0)*a
                z[3] = max(z[3], u*maximum)
        out = t
    return {k: (c*10**r, p*10**r, a*10**((r+1)//2), m)
            for k, (c, p, a, m) in out.items()}


def groups(words, n, d):
    count = Counter()
    for y in words:
        s = str(y)
        q = bytes(ord(s[i])+ord(s[-i-1])-96 for i in range(d))
        count[q, s[d:-d]] += 1
    found = defaultdict(lambda: [0, 0, 0])
    labels = {}
    for (q, v), hit in count.items():
        if q not in labels:
            p, b, j = info(q)
            labels[q] = b, j, 2**j*fib(b+2)
        b, j, lim = labels[q]
        check(hit <= lim, "group bound")
        if n <= 5:
            check(fixed(q, v)[4] == hit, "path count")
        row = found[b, j]
        row[0] += hit == lim
        row[1] += hit
        row[2] = max(row[2], hit)
    out = []
    for (b, j), (c, p, a, m) in sorted(family_sizes(n, d).items()):
        tight, hit, hi = found[b, j]
        out.append((n, d, b, j, c, tight, hit, p-hit, p-a, hi, m))
    check(sum(r[6]+r[7] for r in out) == 9*10**(n-1), "group sizes")
    return out


def target_rows(weights, widths, hits):
    bins = defaultdict(list)
    for y, p in weights.items():
        k = (p-1).bit_length()
        check(1 <= widths[y] <= 2 and hits[y] <= fib(k+2), "global count")
        bins[k].append(y)
    out, total, mixed, best = [], 0, 0, None
    for k in range(1+max(bins)):
        for y in bins[k]:
            total += 1
            mixed += widths[y] == 2
            if best is None or (-hits[y], y) < (-hits[best], best):
                best = y
        out.append((k, total, mixed, hits[best], best, weights[best], widths[best]))
    return out


def census(n):
    check(2 <= n <= 9, "control digits")
    digit_sets = defaultdict(list)
    weights, widths, hits = Counter(), Counter(), Counter()
    for size in range(1, n+1):
        for y, p in profiles(size):
            if y < 10**n:
                weights[y] += p
                widths[y] += 1
    for y in weights:
        digit_sets[len(str(y))].append(y)
        target = parents.add(y)
        if target < 10**n:
            hits[target] += 1
    goals = target_rows(weights, widths, hits)
    del weights, widths, hits
    rows = []
    for size in range(2, n+1):
        for d in range(1 if size <= 7 else size//2, 1+size//2):
            rows += groups(digit_sets[size], size, d)
    return rows, goals


def parse(lines):
    counts, targets = [], []
    for line in lines:
        fields = line.split()
        if fields and fields[0] == "T":
            check(len(fields) == 8, "target columns")
            targets.append(tuple(map(int, fields[1:])))
        else:
            check(len(fields) == 11 and not targets, "family columns")
            counts.append(tuple(map(int, fields)))
    return counts, targets


def native(n):
    result = subprocess.run([ENGINE, str(n)], capture_output=True, text=True, check=True)
    return parse(result.stdout.splitlines())


def witnesses(ks=(0, 1, 2, 3, 4, 8, 20, 50, 100, 200, 500)):
    rows, goals = [], []
    for k in ks:
        p, _, _, _, e = fixed([1]*(k+1), str((k+1)%2))
        check(p == 2**k and e == fib(k+2), "failed to attain fixed-width bound")
        q = [2, 2]+[1]*k
        p1, a, b, c, e1 = fixed(q, str(k%2))
        check(p1 == 6*2**k and b == fib(k+3), "lower example")
        s = "".join(map(str, q))
        goals.append(s+str(2*(k%2))+s[::-1])
        rows.append(dict(k=k, fixed_size=p, fixed_reached=e, total=p1,
                         same=a, shorter=b, overlap=c, global_reached=e1))
    for values, row in zip(parents.run(goals), rows, strict=True):
        check(list(map(int, values)) == [row[key] for key in
              ("same", "shorter", "overlap", "global_reached")]+[0]*4, "older counter")
    return rows


def report(data):
    counts, targets = data
    check(counts and counts[-1][0:2] == (9, 4) and targets[-1][0] == 14, "partial report")
    return dict(family_fields=["digits", "depth", "binary", "large", "groups", "tight",
                "reached", "roots", "nonpalindromic", "largest_reached", "largest_family"],
                families=[list(r) for r in counts],
                target_fields=["k", "targets", "two_widths", "maximum", "first_target",
                               "parents_at_first", "widths_at_first"],
                targets=[list(r) for r in targets], examples=witnesses())


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--full", action="store_true", help="enumerate through nine digits")
    arg.add_argument("--lean", action="store_true")
    arg.add_argument("--write", action="store_true")
    opts = arg.parse_args()
    check(not opts.write or opts.full or opts.lean, "select a report")
    columns()
    n = 9 if opts.full else 5
    data = native(n)
    check(data == census(n), "C++ and Python disagree")
    print("Checked all inputs below", 10**n, flush=True)
    if opts.full:
        store(REPORT, report(data), opts.write)
    else:
        old = json.loads(REPORT.read_text())
        check(old["examples"] == witnesses() and old["families"][:len(data[0])] ==
              [list(r) for r in data[0]], "short controls")
    if opts.lean:
        with TemporaryDirectory() as d:
            verify(opts.write, Path(d))


if __name__ == "__main__":
    main()
