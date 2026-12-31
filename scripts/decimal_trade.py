"""Audit a decimal visit/growth certificate using decimal integers.

The C++ search is optional. The Python pass reads every leaf, constructs
both possible images without bit packing and never calls the search code.
"""
from __future__ import annotations

import argparse
from array import array
from collections import Counter
from hashlib import sha256
import lzma
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_trade_proof as proof  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/decimal_trade.json"
SEARCH = ROOT / "build/native/decimal_trade"


class Tree:
    """Preorder tree. A split is 255 and the outer sum cannot be zero."""

    def __init__(self, raw):
        self.raw = raw
        self.skip = array("I", [0])*len(raw)
        self.ceil = bytearray(raw)
        self.leaves = Counter()

        def read(i, k):
            check(i < len(raw), "truncated tree")
            if raw[i] == 255:
                check(k < proof.DEPTH, "excess depth")
                j = i+1
                top = 0
                for _ in range(19 if k else 18):
                    end = read(j, k+1)
                    top = max(top, self.ceil[j])
                    j = end
                self.ceil[i] = top
            else:
                check(k and raw[i] <= 5, "invalid leaf")
                self.leaves[k] += 1
                j = i+1
            self.skip[i] = j
            return j

        check(read(0, 0) == len(raw), "trailing bytes")

    def lookup(self, sums):
        """An unfinished path returns the maximum over all its completions."""
        u = 0
        for j, digit in enumerate(sums):
            if self.raw[u] != 255:
                break
            u += 1
            for _ in range(int(j == 0), digit):
                u = self.skip[u]
        return self.ceil[u]

    def value(self, x):
        check(x > 0, "positive starts only")
        s = str(x)
        return self.lookup([int(a)+int(b) for a, b in zip(s, s[::-1])]+[0]*proof.DEPTH)

    def verify(self):
        """Build the two integers with the paired sums in opposite orders.

        The low side starts with carry zero. The high side has an unknown
        carry from inside. A width gain shifts its leading digits by one.
        The pairs may overlap and continue with zeros beyond the width.
        """
        raw = self.raw
        total = 0

        def visit(i, k, low, high, power):
            nonlocal total
            if raw[i] == 255:
                j = i+1
                for q in range(int(k == 0), 19):
                    visit(j, k+1, low+q*power, 10*high+q, 10*power)
                    j = self.skip[j]
                return
            total += 1
            a = str(low).zfill(k)[::-1][:k]
            for r in (high, high+1):
                b = str(r)[:k]
                incoming = self.lookup([int(x)+int(y) for x, y in zip(a, b, strict=True)])
                if int(a == b)+2*int(r >= power)+incoming > 1+raw[i]:
                    raise ValueError(f"edge at byte {i}, outputs {a} and {b}")

        visit(0, 0, 0, 0, 1)
        check(total == sum(self.leaves.values()), "leaf coverage")
        return 2*total

    def orbit(self, x, n):
        """Check the one-step and accumulated inequalities on actual integers."""
        initial = x
        start = self.value(x)
        visits = []
        balances = [0]
        for t in range(1, n+1):
            y = x+int(str(x)[::-1])
            gain = len(str(y))-len(str(x))
            pal = int(str(y) == str(y)[::-1])
            if pal:
                visits.append(t)
            check(pal+2*gain+self.value(y) <= 1+self.value(x), "integer transition")
            x = y
            g = len(str(x))-len(str(initial))
            balances.append(len(visits)+2*g-t)
            check(balances[-1]+self.value(x) <= start, "integer balance")
        return dict(start=initial, steps=n, visits=visits, gains=len(str(x))-len(str(initial)),
                    first_price=start, final=x, last_price=self.value(x), balances=balances)


def examples(tree):
    a, b, c = (tree.orbit(x, n) for x, n in ((10001, 17), (902110009, 14), (196, 17)))
    check((len(a["visits"]), a["gains"]) == (10, 6) and a["balances"][-1] == 5,
          "sharp palindromic start")
    check((len(b["visits"]), b["gains"]) == (3, 8) and b["balances"][-1] == 5,
          "sharp nonpalindromic start")
    check(not c["visits"] and c["final"] == 1794102596, "196 orbit")
    check(c["last_price"]+c["balances"][-1] == -1, "strict bound from step 17")
    check([i for i, v in enumerate(c["balances"]) if v == 0] == [0, 2, 4, 8, 10] and
          [(i, v) for i, v in enumerate(c["balances"]) if v > 0] == [(9, 1)], "early 196")
    return [a, b, c]


def audit(raw):
    tree = Tree(raw)
    edges = tree.verify()
    rows, maxima, counts = proof.decode(raw)
    leaves = sum(tree.leaves.values())
    check(maxima[-1] == 5 and counts[-1] == leaves, "compression")
    return dict(sha256=sha256(raw).hexdigest(), bytes=len(raw), leaves=leaves, edges=edges,
                leaves_by_depth={str(k): n for k, n in sorted(tree.leaves.items())},
                distinct_branches=len(rows)-6, examples=examples(tree))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="rebuild the tree with C++")
    parser.add_argument("--lean", action="store_true", help="rebuild and replay the Lean proof")
    parser.add_argument("--jobs", type=int, default=2, help="parallel Lean branch compilations")
    parser.add_argument("--write", action="store_true", help="refresh reports after a complete run")
    args = parser.parse_args()
    check(1 <= args.jobs <= len(proof.PAIRS), "job count")
    raw = lzma.decompress(proof.CODES.read_bytes())
    if args.search or args.write:
        generated = subprocess.run([SEARCH], stdout=subprocess.PIPE, check=True).stdout
        check(generated == raw, "different tree from search")
    result = audit(raw)
    print("Checked", result["edges"], "transitions by integer arithmetic.", flush=True)
    if args.lean or args.write:
        with TemporaryDirectory() as tmp:
            proof.replay(Path(tmp), args.jobs, args.write)
    store(REPORT, result, args.write)


if __name__ == "__main__":
    main()
