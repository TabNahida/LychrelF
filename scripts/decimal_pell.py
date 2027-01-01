"""Count every positive third ancestor of the decimal target 7436 0^n 7436.

The native cross-check uses all mirrored sums, without the inverse theorem.
The recurrence, direct middle tests and weighted path counts are independent
ways to recover the answer, including canonical leading digits.
"""
from __future__ import annotations

import argparse
from collections import Counter
from decimal import Decimal
from math import prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_seven_pairs as pairs  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_pell.json"
PROOF = ROOT/"results/decimal_pell_lean.json"
ENGINE = ROOT/"build/native/decimal_pell"
MODULES = pairs.MODULES+tuple("""
    Padded196 SeparatedCopies PellMiddle PellTally PellFront PellCases PellCut PellFinish
    PellLimb PellInverse PellSources PellCount PellRows PellTotal PellOrbit PellBound
    PellCollar PellBandCount PellTriple PellLengths
    PellSlot PellPack PellTransfer PellInherited
""".split())
KEYS = """
    PellPack.many PellPack.empty_middle PellPack.merge PellPack.frames
    PellCollar.exact_frames PellSlot.sufficient PellSlot.count
    PellLengths.all_widths PellLengths.many_avoiding PellLengths.even PellLengths.odd
    PellCollar.realize PellCollar.exact_count PellCollar.actual PellCollar.agrees
    PellBound.many PellTotal.unique PellTotal.only PellTotal.counts
    PellTotal.initial PellTotal.odd PellTotal.even PellRows.weights
    PellSources.sources PellFront.front PellCut.actual PellFinish.finish PellFinish.narrow
    PellMiddle.transition PellMiddle.transfer PellMiddle.even_count PellMiddle.odd_count
    PellOrbit.before PellOrbit.schedule PellOrbit.all_steps PellBound.power
""".split()


def proof(folder, write):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, KEYS)
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations.")


PATTERNS = {"A": (7, 13, 12), "B": (7, 13, 17), "C": (7, 18, 2),
            "D": (7, 18, 7), "E": (1, 13, 7, 16)}


def splits(pattern):
    return prod(sum(a+b == q for a in range(1 if i == 0 else 0, 10) for b in range(10))
                for i, q in enumerate(pattern))


WEIGHT = {key: splits(value) for key, value in PATTERNS.items()}


def pell(k):
    """Return (P_k, P_{k-1}) using (1+sqrt(2))^k, with P_{-1}=1."""
    check(k >= 0, "negative Pell index")
    a, b = 1, 0
    for bit in bin(k)[2:]:
        a, b = a*a+2*b*b, 2*a*b
        if bit == "1":
            a, b = a+2*b, a+b
    return b, a-b


def counts(n):
    """All positive inputs. n is the number of zero digits between the two 7436s."""
    check(n >= 0, "negative gap")
    k = (n+1)//2
    p, prev = pell(k)
    if n % 2:
        off, same = 5**k*p, 5**k*prev
        return dict(A=294*10**k, B=84*off, C=0, D=56*(1+same), E=0)
    return dict(A=0, B=0, C=21 if n == 0 else 0, D=56, E=144*5**k*p)


def transitions():
    """Derive all edges directly from the two digit columns."""
    edges = Counter()
    for i in range(10):
        for j in range(10):
            for a in range(2):
                for h in range(2):
                    left, u = divmod(i+j+a, 10)
                    b, v = divmod(i+j+h, 10)
                    if u+v == 9:
                        edges[a, b, i+j, left, h] += 1
    return edges


EDGES = transitions()


def paths(length):
    check(length >= 0, "negative middle width")
    row = Counter({(0, 0): 1, (1, 1): 1}) if length % 2 == 0 else Counter()
    for _ in range(length//2):
        out = Counter()
        for (a, b, _, left, h), weight in EDGES.items():
            out[a, b] += weight*row[left, h]
        row = out
    return row


def transfer(n):
    """Independent weighted count by peeling pairs, including all leading zeros."""
    short = paths(n+1)
    long = paths(n)
    inner = dict(A=10**((n+1)//2) if n % 2 else 0, B=short[1, 0],
                 C=int(n == 0), D=1+short[0, 0], E=long[1, 0])
    return {key: value*WEIGHT[key] for key, value in inner.items()}


def mirror(w):
    return int(w or "0")+int(w[::-1] or "0")


def accept(key, w):
    """Direct fixed-width test, with no carry table or path count."""
    check(key in PATTERNS, "unknown row")
    check(not w or (w.isascii() and w.isdigit()), "bad middle")
    check(w or key == "E", "empty short middle")
    z = mirror(w)
    f = 10**len(w)
    if key == "A":
        return z+1 == f
    if key == "C":
        return z == f
    if key == "D" and z == 0:
        return True
    s = z+int(key != "D")
    return s < f and mirror(str(s).zfill(len(w)))+1 == f


def wrap(key, w):
    high, low = "", ""
    for digit in PATTERNS[key]:
        high += str(min(digit, 9))
        low = str(max(0, digit-9))+low
    return high+w+low


def example(key, n):
    """One positive example for a nonempty class. Check its actual additions."""
    check(counts(n)[key] > 0, "empty class")
    k = (n+1)//2
    if key in ("B", "E"):
        middle = "0"*k+"4"+"9"*(k-1)
    elif key == "A":
        middle = "0"*k+"9"*k
    elif key == "C":
        middle = "5"
    else:
        middle = "0"*(n+1)
    check(accept(key, middle), "middle condition")
    x = wrap(key, middle)
    y = x
    for _ in range(3):
        check(y != y[::-1], "early palindrome")
        y = str(mirror(y))
    check(y == "7436"+"0"*n+"7436", "wrong third image")
    return x


def closed_paths(g):
    """00 to 00 in g pairs. The 11 terminal state is excluded."""
    check(g >= 0, "negative gap")
    if not g:
        return 1
    return 5**g*(pell(g-1)[0]-g+1)//2


def check_closed(limit):
    row = Counter({(0, 0): 1})
    for g in range(limit+1):
        check(closed_paths(g) == row[0, 0], "wrong centre carry")
        out = Counter()
        for (a, b, _, left, h), weight in EDGES.items():
            out[left, h] += weight*row[a, b]
        row = out


def packed_count(g, r):
    """Size of the selected subfamily for the zero-padding transfer."""
    check(g >= 4 and r >= 0, "need at least four zeros on each side")
    if r == 0:
        return sum(counts(2*g-1).values())
    centres = 2 if r == 1 else 30*10**(r-2)
    return 56*closed_paths(g)*centres


def packed_exponent(g, r):
    """Three times this power of ten is a lower bound, with no large powers to compute."""
    check(g >= 4 and r >= 0, "need at least four zeros on each side")
    return r+53*(g-1)//49


def pack(g, v):
    """Build and check a third-step merger with 196 0^g v 0^g 196."""
    check(g >= 4, "need at least four zeros on each side")
    if not v:
        fresh = example("B", 2*g-1)
    else:
        check(v.isascii() and v.isdigit() and 5 <= int(v[0])+int(v[-1]) <= 8,
              "the two ends of the middle must sum to 5, 6, 7 or 8")
        # A path 00 -> 01 -> ... -> 01 -> 11 -> 10 -> 00.
        q = [4]+[9]*(g-4)+[14, 14, 4]
        left = "".join(str(max(0, j-9)) for j in q)
        right = "".join(str(min(9, j)) for j in reversed(q))
        fresh = "196"+left+v+right+"196"
    old = "196"+"0"*g+v+"0"*g+"196"
    check(len(old) == len(fresh) and old != fresh, "bad replacement")
    a, b = old, fresh
    for _ in range(3):
        check(a != a[::-1] and b != b[::-1], "early palindrome")
        a, b = str(mirror(a)), str(mirror(b))
    check(a == b, "merger failed")
    return dict(zero_padded=old, new_start=fresh, third=a)


def families():
    check_closed(100)
    odd = []
    for g in range(4, 13):
        row = pack(g, "196")
        d = 10**(g+3)
        check(int(row["third"]) == 7436*(d*d+d+1), "wrong triple")
        odd.append(dict(width=2*g+9, count=448*closed_paths(g), **row))
    samples = [pack(g, v) for g, v in ((4, ""), (4, "3"), (5, "08"), (12, "60001"))]
    return dict(triples=odd, examples=samples,
                exponent_at_16666667=packed_exponent(16_666_667, 0))


def check_native(n, raw):
    """Check exhaustive coverage before comparing the groups to the formula."""
    widths, groups = {}, {}
    for line in raw.splitlines():
        tag, length, *values = line.split()
        width = int(length)
        if tag == "width":
            profiles, starts = map(int, values)
            check(width not in widths and n+5 <= width <= n+8, "bad width")
            check(profiles == 18*19**(width//2-1)*10**(width % 2), "lost profiles")
            check(starts == 9*10**(width-1), "lost inputs")
            widths[width] = profiles
        else:
            check(tag == "row" and width in widths, "row without header")
            size, *pattern = map(int, values)
            key = width, tuple(pattern)
            check(size > 0 and key not in groups, "duplicate or empty row")
            groups[key] = size
    check(len(widths) == 4, "missing input width")
    expected = {(n+(8 if key == "E" else 7), PATTERNS[key]): value
                for key, value in counts(n).items() if value}
    check(groups == expected, "different third ancestors")
    return sum(widths.values())


def native(n):
    return check_native(n, subprocess.check_output([ENGINE, str(n)], text=True))


def report():
    rows = []
    for n in range(65):
        sizes = counts(n)
        check(transfer(n) == sizes, "Pell formula mismatch")
        if n <= 8 or n in (19, 20, 63, 64):
            examples = {key: example(key, n) for key in sizes if sizes[key]}
            rows.append(dict(gap=n, short=sum(sizes.values())-sizes["E"], long=sizes["E"],
                             total=sum(sizes.values()), classes=sizes, examples=examples))
    return dict(target="7436 0^n 7436", steps=3, outer_splits=WEIGHT,
                edges=[list(edge)+[weight] for edge, weight in sorted(EDGES.items())],
                rows=rows, families=families(), native_profiles={str(n): native(n) for n in range(5)})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--gap", type=int, help="give the exact count for one gap")
    mode.add_argument("--native", type=int, choices=range(7),
                      help="enumerate all possible widths and mirrored sums for one gap")
    mode.add_argument("--pack", nargs=2, metavar=("ZEROS", "MIDDLE"),
                      help="show two starts that merge at step three")
    mode.add_argument("--bound", nargs=2, type=int, metavar=("ZEROS", "MIDDLE_WIDTH"),
                      help="give the uniform lower bound under a zero-padding guarantee")
    mode.add_argument("--lean", action="store_true", help="replay both proof checkers")
    p.add_argument("--write", action="store_true")
    opts = p.parse_args()
    if opts.write and (opts.gap is not None or opts.native is not None or opts.pack or opts.bound):
        p.error("a single gap cannot replace a report")
    if opts.lean:
        with TemporaryDirectory() as d:
            proof(Path(d), opts.write)
        return
    if opts.pack:
        for key, value in pack(int(opts.pack[0]), opts.pack[1]).items():
            print(key, value)
        return
    if opts.bound:
        print("At least 3 * 10^"+str(packed_exponent(*opts.bound)),
              "starts inherit the zero-padding guarantee.")
        return
    n = opts.native if opts.native is not None else opts.gap
    if n is not None:
        if n < 0:
            p.error("negative gap")
        if opts.native is not None:
            print("Profiles checked:", native(n))
        sizes = counts(n)
        for key, value in sizes.items():
            print(key, Decimal(value))
        print("Total:", Decimal(sum(sizes.values())))
        return
    data = report()
    store(REPORT, data, opts.write)
    print("Pell counts agree with", sum(data["native_profiles"].values()), "native profiles.")


if __name__ == "__main__":
    main()
