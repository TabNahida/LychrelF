"""Symbolic eight-gap certificates and direct integer checks in bases 2**L-1."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import proof_replay  # noqa: E402
from scripts.five_pairs import next_digits, witness  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ROOT = proof_replay.ROOT
MODULES = ("CodedLychrel", "ScaleDigits", "ScaleColumns", "ScaleParts", "ScaleStretch",
           "ScalePlan", "ScaleData", "ScaleRim", "ScaleOne", "ScaleTwo", "ScaleRight",
           "ScaleBlank", "ScaleGlue", "ScaleTimes", "ScaleRun", "ScaleView", "ScaleTwins",
           "ScaleMass", "ScaleBound", "ScaleFree", "ScaleFamily")
KEYS = ["ScaleDigits."+s for s in (
    "every_width", "free_centers", "common_growth", "arbitrary", "wide_space",
    "capacity", "buffer_step", "reverse_le", "seed_digits", "odd", "even", "simultaneous", "rows_view", "along", "plan_gain",
    "plan_land", "glued_step", "glue", "Block.rim_ok", "Block.one_ok", "Block.two_ok",
    "Block.blank_ok", "Block.oddEnd_ok", "allScales", "stretchOK", "nextOK", "columns_value")]
LEAN = ROOT/"results/scale_digits_lean.json"
REPORT = ROOT/"results/scale_digits.json"
FILES = dict(rim="Rim", one="One", two="Two", blank="Blank", right="Right")
INSERT = (1, 2, 4, 6, 8, 10, 12, 14)
SHORT_INSERT = (1, 1, 1, 1, 3, 5, 7, 9)
ZERO = (0, 0, 0)


def seed(b, center):
    """Central zeros count toward the width. Input is high digit first."""
    check(b >= 31 and all(0 <= d < b for d in center), "illegal digits")
    return ([1, 0, b-3, b-7, b-1, 0, b-25, 0, b-12, 0, b-29] + [0]*24 + list(center)
            + [0]*24 + [b-1, 24, b-1, 11, b-1, 20, b-1, b-1, b-1, 0, 0])


def twins(b, width):
    check(width >= 71, "width below 71")
    side = [0]*((width-71)//2)
    values = ([1], [2]) if width % 2 else ([0, 0], [0, 1])
    return tuple(seed(b, side+m+side) for m in values)


def block(b, name):
    if name == "short13":
        check(b >= 127, "13-digit formula starts in base 127")
        return witness(b)
    if name == "short15":
        return [1, 0, b-3, b-7, b-1, 0, b-25, 6, b-1, 20, b-1, b-1, b-1, 0, 0]
    if name == "rim":
        w = seed(b, [])
        return w[:27]+w[-27:]
    mid = dict(one=[1], two=[2], right=[0, 1], blank=[0, 0])[name]
    return [0]*8+mid+[0]*8


def gaps(L, name):
    extra = 2 if name == "short13" else 0
    return [L+int(j == extra) for j in range(8)]


def watch(b, x):
    """Use two whole integers, independently of all symbolic column checks."""
    check(x and x[0] and all(0 <= d < b for d in x), "bad numeral")
    for _ in range(8*b.bit_length()+2):
        yield x
        x = next_digits(b, x)


def times(trace):
    hits = [t for t, x in enumerate(trace) if x == x[::-1]]
    jumps = [i for i in range(1, len(trace)) if len(trace[i]) != len(trace[i-1])]
    for i, j in zip([0]+jumps, jumps):
        s, t = (trace[n][0]+trace[n][-1] for n in (i, j))
        check(len(trace[j]) == len(trace[i])+1, "invalid growth")
        yield i, j, int(s >= 2)-int(t >= 2), hits


def actual(L, digits, name, expected):
    trace = list(watch(2**L-1, digits))
    rows = list(times(trace))
    check([j-i for i, j, _, _ in rows] == gaps(L, name), "gap lengths")
    check(all(j-i+change == L for i, j, change, _ in rows), "non-tight gap")
    hits = rows[-1][-1]
    if expected is None:
        check(set(hits) <= {2*L}, "early or repeated palindrome")
    else:
        check(hits == expected, "palindrome schedule")
    return trace


def isolated(L, center, zeros=8, stop=None):
    """Compute an inner tape as two integers with explicit zero padding."""
    b = 2**L-1
    check(zeros >= 0 and all(0 <= d < b for d in center), "inner digits")
    y = [0]*zeros + list(center) + [0]*zeros
    for t in range(1, (8*L+1 if stop is None else stop)+1):
        z = next_digits(b, y)
        if len(z) > len(y):
            return t, z
        width = len(y)+int(t > 1 and t % L == 1)
        y = [0]*(width-len(z))+z
    return None, y


def compare(L, width):
    b = 2**L-1
    left, right = twins(b, width)
    slot = width//2
    check(right == left[:slot]+[left[slot]+1]+left[slot+1:], "middle change")
    first = actual(L, left, "rim", [2*L])
    second = actual(L, right, "rim", [])
    k = (width-17)//2
    for x, y in zip(first, second, strict=True):
        check(x[:k] == y[:k] and x[-k:] == y[-k:], "different exterior")
    return dict(L=L, base=b, width=width, shared=k, first_palindrome=2*L,
                end=8*L+1, last_width=len(first[-1]))


def proper(B, word):
    # A digit a+u*i+v*j for independent nonnegative integers i,j.
    for d in word:
        check(0 <= d[0] < B[0] and all(0 <= d[i] <= B[i] for i in (1, 2)),
              "coefficient bounds")


def affine(B, word):
    """The constant term chooses the carry. The slope tests certify it."""
    y = []
    c = 0
    for l, r in zip(word, reversed(word)):
        c, a = divmod(l[0]+r[0]+c, B[0])
        y.append((a, l[1]+r[1]-B[1]*c, l[2]+r[2]-B[2]*c))
    if c:
        y.append((1, 0, 0))
    proper(B, y)
    return y[::-1]


def transition(B, name, x, grow):
    if name == "rim":
        # Two dummy zeros must stay zero and absorb only the scheduled
        # increase. Hence neither interface can transmit a carry.
        y = affine(B, x[:27]+[ZERO]*2+x[27:])
        check(y[27:-27] == [ZERO]*(2+grow), "leak at exterior")
        check(y[0][0] > 0 and (not grow or y[-1][0] > 0), "wrong outer sum")
        return y[:27]+y[-27:]
    y = affine(B, x)
    if name in FILES:
        check(len(y) == len(x), "leak at interior")
        return [ZERO]*int(grow)+y
    check(len(y) == len(x)+grow, "short width")
    return y


def shape(name, x, landing):
    if landing and name in ("one", "blank", "rim", "short15"):
        check(x == x[::-1], "missing palindrome")
    elif name not in FILES or name == "rim" or landing:
        check(any(u[0] > v[0] and u[1] >= v[1] and u[2] >= v[2]
                  for u, v in zip(x, reversed(x))), "uncertain palindrome")


def extra(name, m, x):
    """Recover the new slope from one extra step, then prove n extra steps."""
    first = [(a+v, 0, 0) for a, _, v in x]
    probe = transition((2*m-1, 0, 0), name, first, False)
    slopes = [b-a for (a, _, _), (b, _, _) in zip(x, probe, strict=True)]
    before = [(a+v, u+v, v) for (a, _, v), u in zip(x, slopes)]
    after = [(a+u, 2*u, v) for (a, _, v), u in zip(x, slopes)]
    B = (2*m-1, 2*m, m)
    proper(B, before)
    check(transition(B, name, before, False) == after, "variable stretch")
    shape(name, after, False)
    end = [(a, u, u) for (a, _, _), u in zip(x, slopes)]
    proper((m-1, m, m), end)
    return end, slopes


def symbolic(name, H):
    """Cover all L >= H in a fixed number of column checks."""
    m = 2**H
    B = (m-1, m, m)
    a, b = block(m-1, name), block(2*m-1, name)
    x = [(u, v-u, v-u) for u, v in zip(a, b, strict=True)]
    proper(B, x)
    if name not in FILES or name == "rim":
        shape(name, x, False)
    stops = INSERT if name in FILES else SHORT_INSERT
    patches = []
    for j, (wait, span) in enumerate(zip(stops, gaps(H, name), strict=True)):
        check(1 <= wait < span-(j == 1), "unsafe insertion time")
        for t in range(1, span+1):
            x = transition(B, name, x, t == span)
            shape(name, x, j == 1 and t == span-1)
            if t == wait:
                x, slopes = extra(name, m, x)
                patches.append((wait, slopes))
        if name not in FILES:
            check(x[0] == (1, 0, 0), "leading digit after growth")
            if name == "short13" and j < 2:
                check(x[-1] == ZERO, "low digit before third gap")
            else:
                check(x[-1][0] > 0, "low digit after growth")
    return patches


def proof_data(name):
    source = (ROOT/"formal"/("Scale"+FILES[name]+".lean")).read_text()
    rows = re.findall(r"⟨(\d+),\[([\d,\s]+)\]⟩", source)
    return [(int(t), list(map(int, row.split(",")))) for t, row in rows]


def trial():
    for name in FILES:
        check(symbolic(name, 23) == proof_data(name), "slopes changed for "+name)
    small = []
    for name, lo, H, pal in (("short13", 7, 19, False), ("short15", 5, 16, True)):
        symbolic(name, H)
        for L in range(lo, H+1):
            actual(L, block(2**L-1, name), name, [2*L] if pal else [])
        small.append(dict(formula=name, minimum_L=lo, symbolic_from=H, hit_2L=pal))
    cases = [compare(L, d) for L in range(5, 24) for d in (71, 72)]
    cases += [compare(29, 113), compare(41, 128), compare(64, 73)]
    for L in (5, 7, 22, 23, 31, 41):
        b = 2**L-1
        center = [(i*i*91771+3*i+1) % b for i in range(53)]
        for x in [center, [0]+center+[0], [b-1]*36, [], [0, 0, 0]]:
            actual(L, seed(b, x), "rim", None)
    overflow, z = isolated(14, [16382], 7)
    check(overflow == 112 and len(z) == 23, "seven zeros should fail on step 112")
    return dict(fixed_digits=70, seven_zero_overflow=overflow, small=small, pairs=cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = trial()
    store(REPORT, result, args.write)
    print(f"Verified {len(result['pairs'])} pairs and seven variable-base formulas", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)


if __name__ == "__main__":
    main()
