#!/usr/bin/env python3
"""Check the arbitrary-word identities by exact integer coefficient tests.

The proof of why these tests suffice is in docs/base6-orbits.md. This
verifier uses positional integer arithmetic independently of add_columns.
"""
import argparse
import itertools
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.base6 import BLOCKS, ENDS, coefficients, cores, flip, phase  # noqa: E402

REPORT = ROOT / "results/base6_orbits.json"


def require(truth, message):
    if not truth:
        raise ValueError(message)


def value(word):
    return int(word, 6)


def advance(word):
    return value(word) + value(word[::-1])


def phases(family):
    return [w if family == "A" else flip(w) for w in cores()]


def pair(family, i, letter):
    a, z = BLOCKS[i % 4][letter]
    return (a, z) if family == "A" else (flip(a), flip(z))


def check_local(family, i, table):
    """Check the seed identity, three wrappers and exterior concatenation."""
    c = (i + int(family == "A")) % 2
    h = 1 - c
    up, down = int(i % 4 == 1), int(i % 4 == 3)
    delta = up - down
    H, B, D = h - 5 * up * c, 6**down, 5 * h * down
    word, following = table[i], table[(i + 1) % 12]
    m = len(word)
    require(m == 100 + i // 2 % 2 and len(following) == m + delta, "width")
    require(advance(word) + c == H * 6**m + B * value(following) + D, "core")
    for s in range(3):
        left, right = pair(family, i, s)
        L, R = pair(family, i + 1, s)
        require(len(left) == len(right) == len(L) == len(R) == (1, 3, 4)[s],
                "block width")
        t = 6**len(left)
        require(value(left) + value(right[::-1]) + H == H * t + 6**up * value(L),
                "wrapper high coefficient")
        require(value(right) + value(left[::-1]) + t * (D - c) + c == B * value(R) + D,
                "wrapper constant")
    x, y = ENDS[family][i % 4]
    X, Y = ENDS[family][(i + 1) % 4]
    require(len(x) == len(y) == len(X) == len(Y), "end width")
    require(x[0] != "0" and x[0] != y[-1], "canonical nonpalindrome")
    require(pair(family, i + 1, 0) == (str(5*c), str(5*h)), "padding")
    require(value(x) + value(y[::-1]) + H == 6**up * (B * value(X) + 5*c*down),
            "exterior high coefficient")
    require(value(y) + value(x[::-1]) - c * 6**len(x) == value(Y),
            "exterior constant")


def multiplicity(word, canonical):
    require(len(word) % 2 == 0, "paired word")
    sums = [int(x) + int(y) for x, y in zip(word[:len(word)//2], reversed(word))]
    require(any(q % 2 for q in sums), "a mismatch must survive every split")
    return math.prod(6 - abs(5-q) - int(canonical and i == 0 and q < 6)
                     for i, q in enumerate(sums))


def check_code():
    # First nonzero left symbol after the initial zero resolves the block.
    require([p[0] for p in BLOCKS[0]] == ["0", "033", "0220"], "code")
    for name in ENDS:
        for i, (x, _) in enumerate(ENDS[name]):
            require(x[0] == ("1" if i % 2 == 0 else "5"), "phase")
            require(x[:4] == ("1334" if name == "A" else "1335") or i % 2,
                    "shell distinction")
        table = phases(name)
        require(len({table[j] for j in (0, 4, 8)}) == 3, "central distinction")
        for i in range(12):
            check_local(name, i, table)
        require([multiplicity("".join(pair(name, 0, s)), False)
                 for s in range(3)] == [6, 60, 360], "pair counts")


def compare_shorter(family):
    """Use phase 8 with an outer neutral pair removed, then four additions."""
    M = phases(family)[8]
    l, r = pair(family, 0, 0)
    require((M[0], M[-1]) == (l, r), "phase-eight neutral pair")
    x, y = ENDS[family][0]
    # Finite literal controls include the extension down to zero padding.
    for k in range(6):
        word = x + l*k + M[1:-1] + r*k + y
        for i in range(4):
            require(word != word[::-1], "shorter entry")
            n = advance(word)
            out = ""
            while n:
                n, digit = divmod(n, 6)
                out = str(digit) + out
            word = out
        require(word == phase("", k, 0, family), "comparison")
    return M[1:-1]


def verify():
    check_code()
    rows = {}
    tests = 0
    for name in ENDS:
        short = compare_shorter(name)
        codes = ["".join(p) for n in range(5) for p in itertools.product("012", repeat=n)]
        codes.append("2102"*30)
        for code in codes:
            for k in (0, 1, 5):
                word = phase(code, k, 0, name)
                for i in range(24):
                    following = phase(code, k, i + 1, name)
                    require(word[0] != word[-1] and advance(word) == value(following),
                            "literal control")
                    word = following
                    tests += 1
                require(word == phase(code, k + 6, 0, name), "two returns")
        word = phase(family=name)
        rows[name] = {
            "digits": word, "decimal": value(word),
            "preimage_factor": multiplicity(word, True),
            "shorter_core": short, "phases": phases(name),
        }
    require(rows["A"]["shorter_core"] == flip(rows["B"]["shorter_core"]),
            "shorter complementary cores")
    def polynomial(q, r):
        return q**4 - 6*q**3*r - 60*q*r**3 - 360*r**4
    require(polynomial(7764368, 10**6) < 0 < polynomial(7764369, 10**6), "root")
    return {"base": 6, "period": 12, "growth": 6,
            "seed_equalities": 24, "wrapper_equalities": 72, "exterior_equalities": 24,
            "literal_additions": tests, "families": rows,
            "orbit_counts_per_family": coefficients(40, orbits=True),
            "preimage_multipliers": coefficients(40, preimages=True)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    result = verify()
    text = json.dumps(result, indent=2) + "\n"
    if options.write:
        REPORT.write_text(text)
    require(REPORT.read_text() == text, "report mismatch")
    print("Verified both families and all wrapper coefficients,",
          result["literal_additions"], "additional literal additions")
