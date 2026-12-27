"""Count and index sharp output pairs with periods two and odd v in bases >= 4."""

import argparse
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, strip_limits as limits, strip_periods as strips  # noqa: E402
from scripts.strip_shapes import flip  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


MODULES = (*limits.MODULES, "AltPaths", "AltMatrix", "AltWeights", "AltShared", "AltGate",
           "AltHeads", "AltCounts", "AltTotal", "AltRead", "AltDistinct", "AltFive",
           "AltThree", "AltRows", "AltSeven", "AltWide", "AltStarts")
KEYS = ["Ribbon.Farey.AltCount."+name for name in (
    "twoStarts", "fixedStart", "exactWide", "tripleCount", "sevenCount", "count", "oneSeven", "ascending",
    "rowIff", "fiveType", "longest", "restrict", "values", "decode", "double",
    "orderRecord", "spells_iff")] + ["Ribbon.Farey.integerRule"]
LEAN = ROOT/"results/strip_alternating_lean.json"
REPORT = ROOT/"results/strip_alternating.json"


def number(b, v):
    """Literal word pairs. Do not weight a pair twice if two boundaries work."""
    check(b >= 4 and v >= 3 and v % 2 == 1, "need b >= 4 and odd v >= 3")
    if v == 3:
        return 2 if b == 4 else 10*b-12
    t = (v-5)//2
    g = 2 if b == 4 else 1
    if t == 0:
        return 2
    if t == 1:
        return 16*(b-3)+4*g
    return 64*(b-3)*4**(t-2)+14*g*3**(t-2)


@lru_cache(maxsize=1024)
def edges(b, x, p):
    """Enumerate outgoing edges from p=2c+d, keyed by the high output digit."""
    c, d = divmod(p, 2)
    out = {}
    for a, f in product(range(2), repeat=2):
        q = x+b*a-c
        y = q+f-b*d
        if 0 <= y < b and 0 <= q <= 2*b-2:
            check(y not in out, "ambiguous outgoing label")
            out[y] = 2*a+f
    return out


@lru_cache(maxsize=1024)
def heads(b, x, z, r=4):
    """Read r common high letters with opposite low phases. No pattern table."""
    out = []
    for p, q in product(range(4), repeat=2):
        def visit(a, d, word):
            if len(word) == r:
                out.append((p, q, a, d, word))
                return
            left, right = (z, x) if len(word) % 2 else (x, z)
            g, h = edges(b, left, a), edges(b, right, d)
            for y in sorted(g.keys() & h.keys()):
                visit(g[y], h[y], word+(y,))
        visit(p, q, ())
    return tuple(sorted(out, key=lambda row: row[-1]))


def triples(b, x, z):
    """For each length-three high word return all possible starts, ascending low."""
    if b == 4:
        return {w: starts for w in product(range(b), repeat=3)
                if strips.primitive(w) and (starts := [p for p in range(4)
                   if strips.trace(b, (x, z), w, divmod(p, 2), 7)])}
    words = {}
    for p, q, a, _, w in heads(b, x, z, 2):
        for y, f in edges(b, x, a).items():
            if f == q:
                words.setdefault(w+(y,), []).append(p)
    return words


@lru_cache(maxsize=128)
def tails(b, x, z, n, q):
    """vectors[i][p] counts paths from p to q at positions i through n-1."""
    rows = [tuple(int(j == q) for j in range(4))]
    for i in reversed(range(n)):
        d = z if i % 2 else x
        rows.append(tuple(sum(rows[-1][r] for r in edges(b, d, p).values()) for p in range(4)))
    return tuple(reversed(rows))


def block(b, v, x, z):
    """Count letters and paths for one ascending low pair."""
    if v == 3:
        rows = triples(b, x, z)
        return len(rows), sum(map(len, rows.values()))
    prefixes = heads(b, x, z)
    check(len({r[-1] for r in prefixes}) == len(prefixes), "repeated joint prefix")
    n = sum(tails(b, x, z, v-4, q)[0][a] for _, q, a, _, _ in prefixes)
    return n, n


def groups(b, v):
    """Representative ascending low pair and row multiplicity, for fast indexing."""
    yield 0, 1, 1
    if b == 4 or v == 3:
        yield 0, 2, 1
    yield 1, 2, b-3
    yield b-2, b-1, 1
    if b == 4:
        yield 1, 3, 1


def select(b, v, rank):
    """Index the pairs from zero, alternating ascending rows and their complements."""
    check(0 <= rank < number(b, v), "rank outside range")
    k, reverse = divmod(rank, 2)
    for x, z, rows in groups(b, v):
        size, _ = block(b, v, x, z)
        if k < rows*size:
            i, k = divmod(k, size)
            x, z = x+i, z+i
            break
        k -= rows*size
    else:
        raise ValueError("missing low pair")
    if v == 3:
        w, starts = sorted(triples(b, x, z).items())[k]
        start = min(starts)
    else:
        for start, q, p, _, w in heads(b, x, z):
            dp = tails(b, x, z, v-4, q)
            if k < dp[0][p]:
                break
            k -= dp[0][p]
        else:
            raise ValueError("missing prefix")
        digits = list(w)
        for i, weights in enumerate(dp[1:]):
            for y, s in sorted(edges(b, z if i % 2 else x, p).items()):
                if k < weights[s]:
                    digits.append(y)
                    p = s
                    break
                k -= weights[s]
            else:
                raise ValueError("missing suffix")
        check(k == 0 and p == q, "incorrect join")
        w = tuple(digits)
    result = (x, z), w, divmod(start, 2)
    return flip(b, *result) if reverse else result


def verify(b, v):
    count = paths = 0
    for x, z in combinations(range(b), 2):
        n, h = block(b, v, x, z)
        count += 2*n
        paths += 2*h
    check(count == number(b, v), "digit counts differ")
    check(paths == (12*b-18 if v == 3 and b >= 5 else count), "path counts differ")
    return count, paths


def report(data):
    rows = [r for r in data["rows"] if r[0] >= 4 and r[1] == 2]
    check([tuple(r[:3]) for r in rows] == [r for r in limits.jobs() if r[0] >= 4 and r[1] == 2],
          "unexpected parameter list")
    for b, _, v, m, n, _ in rows:
        check(m == limits.limit(b, 2, v) and n == verify(b, v)[1], "census mismatch")
    samples = 0
    for b in range(4, 14):
        for v in (*range(3, 30, 2), 51, 101, 201):
            n, _ = verify(b, v)
            m = limits.limit(b, 2, v)
            for i in sorted({0, 1, n//3, n//2, n-2, n-1}):
                x, y, h = select(b, v, i)
                strips.integer(b, x, y, h, m, cycle=False)
                check(strips.trace(b, x, y, h, m+1) is None, "past the ceiling")
                samples += 1
    table = [[b, v, *verify(b, v)] for b in (4, 5, 10) for v in (3, 5, 7, 9, 11, 51, 201)]
    return dict(jobs=len(rows), native_reach_v=sum(r[5] for r in rows),
                native_maximizers=sum(r[4] for r in rows), integer_samples=samples,
                pairs=sum(number(r[0], r[2]) for r in rows), base_v_pairs_paths=table)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="recompute the independent native census")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    data = json.loads(limits.REPORT.read_text())
    if args.search:
        check(limits.census(ROOT/"build/native/strip_limits") == data["rows"], "census differs")
    result = report(data)
    store(REPORT, result, args.write)
    print("Verified", result["integer_samples"], "integer witnesses", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
