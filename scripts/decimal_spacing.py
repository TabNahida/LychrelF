"""Palindromes at 27 followed by a return of both 27-digit ends at 40.

Two-copy checks plus an affine concatenation identity suffice. The
argument and the generating functions are in docs/decimal-spacing.md.
"""
from __future__ import annotations

import argparse
from functools import cache
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_palindrome as dp  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_spacing.json"
LEAN = ROOT/"results/decimal_lengths_lean.json"
SOURCE = ROOT/"formal/DecimalTable.lean"
SEED = "102592279571793202267237997620779799280072386219139718687318530"
WIDTH = 63
DEPTH = 27
GAP = 69
MARK = 27
END = 40


@cache
def trajectory():
    return tuple(dp.iterate(SEED, END))


def halves(x):
    return x[:len(x)//2], x[len(x)//2:]


def add(x):
    """Unbounded input length, for checking individual examples."""
    carry = 0
    out = []
    for a, b in zip(x, reversed(x)):
        carry, z = divmod(int(a)+int(b)+carry, 10)
        out.append(str(z))
    if carry:
        out.append("1")
    return "".join(reversed(out))


@cache
def short_copy(m):
    """All possible spacings below the maximum phase width."""
    check(GAP <= m < 78, "short spacing")
    y = SEED+"0"*(m-WIDTH)+SEED
    out = []
    for i, x in enumerate(trajectory()):
        a, c = halves(x)
        check(len(y) == len(x)+m and y.startswith(a) and y.endswith(c), "two-copy ends")
        block = y[len(a):-len(c)]
        if i == MARK:
            check(block == block[::-1], "central palindrome")
        out.append(block)
        if i < END:
            y = add(y)
    return tuple(out)


def inserted(t, m):
    if m < 78:
        return short_copy(m)[t]
    x = trajectory()[t]
    high, low = halves(x)
    return low+"0"*(m-len(x))+high


def build(t, spacings):
    """Predict phase t directly, with no repeated additions."""
    check(0 <= t <= END and spacings == spacings[::-1] and
          all(type(m) is int and m >= GAP for m in spacings), "spacings")
    a, c = halves(trajectory()[t])
    return a+"".join(inserted(t, m) for m in spacings)+c


def weights():
    q = dp.sums(SEED, SEED)
    w = [min(v+1, 19-v) for v in q]
    return prod(w[:DEPTH]), prod(w[:WIDTH//2]), prod(w)


def counts(n):
    """Count distinct inputs in the construction and distinct middle visits."""
    check(n >= WIDTH, "width")
    h, r, p = weights()

    def coefficient(center, pair):
        # (center + pair X)/(1 - pair Y), where X and Y start at 69 and 138.
        # Keep only a ring of the last 138 cumulative coefficients by parity.
        partial = [0]*(2*GAP)
        for i in range(n-WIDTH+1):
            coefficient = (center if i == 0 else pair if i >= GAP else 0)
            j = i % len(partial)
            coefficient += pair * partial[j]
            partial[j] = coefficient + partial[j-2]
        return coefficient

    total = coefficient(r, p)
    check(total % h == total % 2 == 0, "multiplicity")
    return dict(width=n, digits=total//h, sums=total//2, palindromes=coefficient(1, 1))


def finite_word(n, k, key):
    """Decode the k changed sums and, at odd width, the center digit."""
    check(65 <= n < 132 and 0 <= k <= 3 and key >= 0, "fill parameters")
    if n % 2:
        key, digit = divmod(key, 10)
        mid = str(digit)
    else:
        mid = ""
    q = dp.sums(SEED, SEED) + [0]*3
    q = q[DEPTH:n//2]
    for i in range(k):
        key, q[-1-i] = divmod(key, 19)
    check(not key, "extra fill digits")
    u, v, _ = dp.least_and_count(q, False)
    return SEED[:DEPTH]+u+mid+v+SEED[-DEPTH:]


def search(folder):
    out = subprocess.check_output([folder/"decimal_fill"], text=True)
    entries = []
    for n, line in zip(range(65, 132), out.splitlines(), strict=True):
        i, size, code, x = line.split()
        k, key = int(size), int(code)
        check(n == int(i) and x == finite_word(n, k, key), "fill search")
        entries.append([k, key])
    return entries


def examples(entries):
    result = {}
    for n, (k, key) in zip(range(65, 132), entries, strict=True):
        initial = finite_word(n, k, key)
        check(len(initial) == n, "initial width")
        y = initial
        for t in range(END+1):
            check((y[::-1] == y) == (t == MARK), "visit")
            if t < END:
                y = str(int(y)+int(y[::-1]))
        check(y[:DEPTH] == initial[:DEPTH] and y[-DEPTH:] == initial[-DEPTH:],
              "return at forty")
        result[n] = initial
    return result


def table(witnesses):
    rows = []
    for n in range(65, 141):
        x = witnesses[n] if n < 132 else build(0, [n-WIDTH])
        path = dp.iterate(x, END)
        check([len(y)-n for y in path] == [len(y)-WIDTH for y in trajectory()],
              "translated width schedule")
        u = int(x[DEPTH:-DEPTH])
        v = int(path[-1][DEPTH:-DEPTH])
        rows.append(f"({u}, {path[MARK]}, {v})")
    return """import DecimalLengths

/-! Generated from the decimal width witnesses by scripts/decimal_spacing.py. -/
namespace DecimalLengths
open DecimalException
set_option maxHeartbeats 0
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024

def rows : List Row := [
  %s]

theorem all_widths (n : Nat) (h : n = 63 ∨ 65 ≤ n) :
    ∃ x : Nat, Example n x := by
  rcases h with eq | lo
  · subst n
    exact ⟨seed, by decide, DecimalException.sharp.2⟩
  by_cases bound : n < 141
  · have ok : consecutive 65 rows = true := by decide +kernel
    exact interval ok n lo (by rw [show rows.length = 76 by decide]; omega)
  · have big := large (n-63) (by omega)
    rw [show 63+(n-63) = n by omega] at big
    exact ⟨_, big⟩

#print axioms all_widths
end DecimalLengths
""" % ",\n  ".join(rows)


def verify(entries=None):
    if entries is None:
        entries = json.loads(REPORT.read_text())["fills"]
    check(table(examples(entries)) == SOURCE.read_text(), "finite witness table")
    report = json.loads(dp.REPORT.read_text())
    check(report["conclusion"]["digit_minimum"] == SEED, "minimum")
    xs = trajectory()
    check(max(map(len, xs)) == 78 and len(xs[MARK]) == 72 and
          xs[END].startswith(SEED[:DEPTH]) and xs[END].endswith(SEED[-DEPTH:]), "end facts")
    check(all((x[:8] == x[-8:][::-1]) == (i == MARK) for i, x in enumerate(xs)), "other times")
    checks = {}
    for m in range(GAP, 78):
        blocks = short_copy(m)
        checks[str(m)] = sha256("\n".join(blocks).encode()).hexdigest()
    # At the marked time, the exceptional short blocks differ within
    # the first 36 positions. For all other lengths there is a run of
    # zeros after this prefix, terminated by a one.
    h, l = halves(xs[MARK])
    check(h[0] == "1" and h == l[::-1], "palindromic halves")
    check(len({inserted(MARK, m)[:36] for m in range(69, 73)}) == 4 and
          all(inserted(MARK, m) == l+"0"*(m-72)+h for m in range(72, 78)), "prefix code")
    for spaces in ([], [69], [70, 70], [69, 72, 88, 75, 88, 72, 69]):
        w = build(0, spaces)
        for i in range(1, END+1):
            w = add(w)
            check(w == build(i, spaces), "concatenation")
    factor, center, pair = weights()
    for c, lower in ((pair, 221869), (1, 102285)):
        def f(n):
            return n**138-n**136*100000**2-c*100000**138
        check(f(lower) < 0 < f(lower+1), "root bracket")
    return dict(fills=entries, two_copy_sha256=checks, leading=factor, central=center, pair=pair,
                counts=[counts(n) for n in (63, 132, 500, 1000, 3000)])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--keep", type=Path)
    ap.add_argument("--width", type=int, default=1000)
    ap.add_argument("--example", action="store_true")
    a = ap.parse_args()
    if a.width < WIDTH or a.example and a.width == 64:
        ap.error("counts start at 63, examples have width 63 or at least 65")
    if a.keep and not a.lean or a.write and not (a.lean or a.search):
        ap.error("--keep needs --lean, --write needs --search or --lean")
    data = verify(search(a.bin_dir) if a.search else None)
    store(REPORT, data, a.search and a.write)
    if a.lean:
        from scripts.block_replay import verify as replay
        names = ["DecimalLengths.all_widths"]
        modules = [("EndAgreement", None), ("DecimalException", dp.NAMES),
                   ("DecimalLengths", ["DecimalLengths.large", "DecimalLengths.interval"]),
                   ("DecimalTable", names)]
        with TemporaryDirectory() as tmp:
            report, _ = replay(a.keep or Path(tmp), modules, names, REPORT)
            store(LEAN, report, a.write)
    if a.example:
        if WIDTH < a.width < 132:
            print(finite_word(a.width, *data["fills"][a.width-65]))
        else:
            print(build(0, [a.width-WIDTH] if a.width > WIDTH else []))
    elif a.width < 132 and a.width != WIDTH:
        print("This width is outside the spacing family. Use --example for a finite witness.")
    else:
        print(counts(a.width))


if __name__ == "__main__":
    main()
