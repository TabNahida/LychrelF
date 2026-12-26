"""Turn an ordinary paired return with complementary extreme digits into codes.

All tuples are most significant first. Verify the exterior, normalized center
and both possible changes of orientation independently of the search.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import paired_seeds as paired, proof_replay, quinary  # noqa: E402
from scripts.catalogue_terms import number  # noqa: E402
from scripts.return_seeds import check, fingerprint, step, store  # noqa: E402

REPORT = ROOT / "results/switch_codes.json"
LEAN = ROOT / "results/switch_codes_lean.json"
MODULES = (*paired.replay.MODULES, "RunShell", "SwitchLayer", "SwitchStep", "SwitchRead",
           "SwitchOrbits", "SwitchCount")


@dataclass(frozen=True)
class Row:
    b: int
    left: tuple
    right: tuple
    core: tuple
    high: int

    @property
    def low(self):
        return self.b-1-self.high

    def blocks(self, switch):
        if not switch:
            return (self.high,), (self.low,)
        if len(self.core) % 2:
            return self.core, self.core
        return self.core+(self.low,), (self.high,)+self.core

    def body(self, code):
        # Write the two sides from the outside in. A switch changes
        # orientation after its two blocks. Never recopy the inner word.
        left, right = [], []
        flipped = False
        for bit in code:
            x, y = self.blocks(bit)
            if flipped:
                x, y = self.invert(x), self.invert(y)
            left.extend(x)
            right.extend(reversed(y))
            flipped ^= bool(bit)
        left.extend(self.invert(self.core) if flipped else self.core)
        left.extend(reversed(right))
        return tuple(left)

    def invert(self, block):
        return tuple(self.b-1-x for x in block)

    def word(self, code):
        return self.left + self.body(code) + self.right


def plus(b, x, y, carry):
    """The two summands are fixed-width. The initial carry may be -1."""
    out = []
    for a, d in zip(reversed(x), reversed(y), strict=True):
        carry, rem = divmod(a+d+carry, b)
        out.append(rem)
    return carry, tuple(reversed(out))


def link(r, s):
    b, n = r.b, r.b-1
    i, j = len(r.core), len(s.core)
    c = int(s.high > 0)
    a, d = b**int(i < j), b**int(i > j)
    check(r.b == s.b and r.high in (0, n) and len(r.left) == len(r.right), "layout")
    check(i//2 == j//2 and r.left and r.left[0] and r.left != r.right[::-1], "outside")
    # Put the complete increase in length at the exterior boundary.
    u, x = plus(b, r.left, r.right[::-1], 1-a*d*c)
    v, y = plus(b, r.right, r.left[::-1], 0)
    if a*d == b:
        check(x[-1] == 0, "high position")
        x, u = (u,)+x[:-1], 0
    check(u == 0 and x == s.left and v == c and y == s.right, "exterior step")

    def val(word):
        return number(b, word)

    t = b**i
    alpha, beta = a*c-1, 1-d*(1-c)
    check(t*a == d*b**j and val(r.core)+val(r.core[::-1])+alpha*t+beta == d*val(s.core),
          "core equation")
    # Prepended pads preserve the incoming orientation. The longer
    # symbol exchanges c and 1-c for the word nested inside.
    for switch in (False, True):
        x, y = r.blocks(switch)
        X, Y = s.blocks(switch)
        check(len(x) == len(y) == len(X) == len(Y), "letter width")
        scale = b**len(x)
        h = 1-c if switch else c
        check(val(x)+val(y[::-1])+scale*alpha == a*val(X)+(a*h-1), "upper link")
        check(val(y)+val(x[::-1])+beta == d*val(Y)+scale*(1-d*(1-h)), "lower link")
    return int(d == b)


def rows(job, seed):
    b, bits, carries, e, w, radius = job
    check(len(carries) == len(bits) and set(carries+bits) <= set("01"), "bits")
    check(len(seed) == 2*(w+radius)+e and w and e in (0, 1), "length")
    check(seed[0] and all(0 <= x < b for x in seed), "numeral")
    result = []
    word = seed
    for i, flag in enumerate(bits):
        high = (b-1)*int(carries[i-1])
        k, parity = divmod(e+bits[:i].count("1"), 2)
        z = w+k
        r = Row(b, word[:w], word[-w:], word[z:-z], high)
        check(len(r.core) == 2*radius+parity and word == r.word([0]*k), "strip")
        result.append(r)
        word = step(b, word)
        check(len(word) == 2*z+len(r.core)+int(flag), "overflow")
    h, rem = divmod(bits.count("1"), 2)
    check(h and not rem and word == result[0].word([0]*h), "cycle")
    check(sum(link(x, y) for x, y in zip(result, result[1:]+result[:1])) == h, "L count")
    return result


def power(m):
    check(m >= 1, "power")
    b = 2**m
    bits = ("0"*m+"1")*2
    return (b, bits, bits, 0, 2, 2), (1, 0, b-1, b-1, b-2, b-1, 0, 0)


def catalogue():
    for m in range(1, 6):
        yield f"power:{m}", *power(m)
    old = json.loads((ROOT/"results/paired_periods.json").read_bytes())
    for i, row in enumerate(old["rows"]):
        b = row["base"]
        for j, hit in enumerate(row["neutral"]):
            for center in hit["centers"]:
                if "example" not in center:
                    continue
                x, a, z, y = center["example"]["phases"][0]
                literal = tuple(int(d, b) for d in x+z+y)
                e = center["odd"]
                job = b, hit["bits"], hit["carries"], e, len(x), len(z)//2
                yield f"periods:{i}:{j}:{e}", job, literal
    for i, (job, seed) in enumerate(quinary.inputs(), 1):
        yield f"quinary:{i}", job, seed
    for i, (job, seed) in enumerate(zip(paired.targets(), paired.read(), strict=True), 1):
        yield f"paired:{i}", job, seed


def literal_tests(tab, limit=3):
    b = tab[0].b
    for length in range(limit+1):
        for code in product([0, 1], repeat=length):
            w = tab[0].word(code)
            for r, s in zip(tab, tab[1:]+tab[:1]):
                check(w != w[::-1], "fixed mismatch")
                w = step(b, w)
                if len(r.core) > len(s.core):
                    code = (0,)+code
                check(w == s.word(code), "literal transition")


def record(name, job, seed):
    b, bits, c, e, w, radius = job
    tab = rows(job, seed)
    if b <= 16:
        literal_tests(tab)
    j = next(i for i, r in enumerate(tab) if len(r.core) % 2)
    r = tab[j]
    m = len(r.core)
    first = next(i+1 for i, (x, y) in enumerate(zip(r.core, reversed(r.core)))
                 if (x, y) != (r.high, r.low))
    return dict(source=name, base=b, schedule=bits, carries=c, initial_width=len(seed),
                long_phase=j, long_width=2*w+m, switch=m, first_difference=first,
                input_sha256=fingerprint(seed))


def census():
    entries = []
    for name, job, seed in catalogue():
        entries.append(record(name, job, seed))
    return dict(bases=len({z["base"] for z in entries}), entries=entries)


def parse(code):
    check(set(code) <= set("01"), "expected binary code")
    return tuple(map(int, code))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--seed", nargs=2, metavar=("SOURCE", "CODE"))
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--keep", type=Path)
    args = ap.parse_args()
    if args.seed:
        target, code = args.seed
        if target.startswith("power:"):
            job, seed = power(int(target.split(":")[1]))
        else:
            job, seed = next((job, v) for name, job, v in catalogue() if name == target)
        output = rows(job, seed)[0].word(parse(code))
        print(("" if job[0] <= 10 else ",").join(map(str, output)))
        return
    data = census()
    store(REPORT, data, args.write)
    print("Verified", len(data["entries"]), "returns in", data["bases"], "bases")
    if args.lean:
        keys = ["SwitchPowers."+s for s in ("link", "good", "every", "many", "digits200")]
        with TemporaryDirectory() as folder:
            result = proof_replay.verify(args.keep or Path(folder),
                                         (*MODULES, "PowerBases", "SwitchPowers"), keys)
        store(LEAN, result, args.write)
        print("Checked", result["declarations_checked"], "declarations in both kernels")


if __name__ == "__main__":
    main()
