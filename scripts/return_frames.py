"""Simultaneous end agreements for arbitrarily many finite rounds in bases 7 and 10."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import block_replay, decimal_ends  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

SOURCE = ROOT/"formal/ReturnFrames.lean"
PROOF = ROOT/"results/return_frames_lean.json"
DATA = ROOT/"results/return_frames.json"
COMMON = ("EndAgreement", "EndPattern", "MiddleDigits", "MiddleFlat", "MiddleGrowth",
          "MiddleDefect", "MiddleBound", "MaximumWord", "SlidingEnds")
TWO = [
    ("1", "436230", "502164", "4"),
    ("6", "230436", "535131", "5"),
]
THREE = [
    ("43042403", "0", "6", "31413034"),
    ("11610412", "0", "6", "62140101"),
    ("22014541", "6", "0", "13542012"),
]


def number(b, s):
    if len(s) < 500:
        return int(s or "0", b)
    k = len(s)//2
    return number(b, s[:-k])*b**k+number(b, s[-k:])


def digits(b, n, size):
    check(0 <= n < b**size, "middle overflow")
    out = []
    while n:
        n, d = divmod(n, b)
        out.append(str(d))
    return "".join(reversed(out)).zfill(size)


def bar(b, s):
    return "".join(str(b-1-int(digit)) for digit in s)


def wrap(row, k, gap):
    h, u, v, l = row
    return h+u*k+gap+v*k+l


def step(b, s):
    return number(b, s)+number(b, s[::-1])


def equations(base, rows, bits, free):
    def num(s):
        return number(base, s)

    result = []
    check(len(rows) == len(bits), "phase count")
    for i, (h, u, v, l) in enumerate(rows):
        check(len(h) == len(l) and len(u) == len(v) > 0 and h[0] != "0", "row shape")
        check(h != l[::-1], "symmetric ends")
        H, U, V, L = rows[(i+1) % len(rows)]
        check(len(h) == len(H) and len(u) == len(U), "row width")
        g = int(bits[i])
        cases = set()
        for k in (0, 1):
            y, x = h+u*k, v*k+l
            a = num(y)+num(x[::-1])-base**g*num(H+U*k)
            d, rest = divmod(num(x)+num(y[::-1])-num(V*k+L), base**len(x))
            check(not rest and -1 <= a < base**g and d in (0, 1), "exterior equation")
            cases.add((g, a, d))
        check(len(cases) == 1, "exterior depends on padding")
        g, a, d = cases.pop()
        if free:
            b = base**len(u)
            fixed = num(u)+num(v[::-1])+a*b
            check(0 <= fixed and fixed+2 <= base**g*b, "guard block")
        else:
            check(a+1 == base**g*d and U == str((base-1)*d) and V == bar(base, U),
                  "non-neutral step")
        result.append([g, a, d])
    return result


def family(case, i, k, z):
    row = case["rows"][i]
    b = case["base"]
    if not case["free"]:
        z = bar(b, row[3])+z+bar(b, row[0])
    return wrap(row, k, z)


def inward(b, core, loss):
    """The deficit from an all-maximal word adds to its fixed-width reversal."""
    check(loss in (0, 1) and len(core) >= loss, "invalid reduction")
    n, rem = divmod(step(b, bar(b, core)), b**loss)
    check(rem == 0, "low digit at L")
    return bar(b, digits(b, n, len(core)-loss))


def trace(case, k, n, core):
    """Compare the formula to ordinary integer addition at every step."""
    check(k >= 0 and n >= 0, "negative padding")
    b, p = case["base"], len(case["rows"])
    free = case["free"]
    r = k+n*p if free else k
    x = family(case, 0, r, core)
    start = x
    keep = len(case["rows"][0][0])+k*len(case["rows"][0][1])
    for t in range(p*n):
        i = t % p
        g, a, d = case["shifts"][i]
        check(x != x[::-1], "palindrome in protected interval")
        if free:
            _, u, v, _ = case["rows"][i]
            z = u+core+v
            core = digits(b, step(b, z)+a*b**len(z)+d, len(z)+g)
            r -= 1
        else:
            core = inward(b, core, g)
            r += g
        y = family(case, (i+1) % p, r, core)
        check(len(y) == len(x)+g and step(b, x) == number(b, y), "integer transition")
        if i == p-1:
            check(start[:keep] == y[:keep] and start[-keep:] == y[-keep:], "lost a fixed end")
        x = y
    check(x != x[::-1], "palindrome at last step")
    return x


def certificate():
    rows = [(7, "01", True, TWO), (7, "100", False, THREE)]
    for bits, words in decimal_ends.WITNESSES.items():
        rows.append((10, bits, len(bits) != 11, decimal_ends.phases(bits, words)))
    cases = []
    for b, bits, free, phases in rows:
        p, g = len(bits), bits.count("1")
        shifts = equations(b, phases, bits, free)
        case = dict(base=b, period=p, growth=g, free=free,
                    rows=list(map(list, phases)), shifts=shifts)
        top = str(b-1)
        if not free:
            u = phases[0][0]+bar(b, phases[0][3])
            width = len(u)+g
            x = family(case, 0, 0, top*g)
            check(number(b, x) == (number(b, u)+1)*(b**width-1), "repdigit factor")
            case.update(coefficient=u, initial=x, after_one=trace(case, 0, 1, top*g))
        for k, n in ((0, 0), (0, 1), (1, 2), (8, 5)):
            if not free:
                check(trace(case, k, n, top*(n*g)) == family(case, 0, k+n*g, ""), "shrinking run")
            guard = "" if free else top*(n*p)
            for z in ("", "00000123605"):
                trace(case, k, n, guard+z+guard)
        cases.append(case)
    return cases


def source(cases):
    keys = []

    def word(s):
        return "["+",".join(s)+"]"

    lines = ["""import SlidingEnds

-- Generated by scripts/return_frames.py from results/return_frames.json.
namespace ReturnFrames
open Coded EndPattern EndAgreement SlidingEnds
set_option maxRecDepth 16384
set_option maxHeartbeats 0
abbrev seven : 1 < 7 := by decide
abbrev ten : 1 < 10 := by decide
"""]
    for item in cases:
        b, p, g = item["base"], item["period"], item["growth"]
        tag = f"p{p}"
        hb = "seven" if b == 7 else "ten"
        first, path = tag+"_0", tag+"_path"
        edges = []
        for i, (row, (l, a, d)) in enumerate(zip(item["rows"], item["shifts"], strict=True)):
            lines.append(f"def {tag}_{i} : Row {b} := ⟨"+",".join(map(word, row))+"⟩")
            edges.append(f"⟨{l},{a+1},{d},{tag}_{(i+1)%p}⟩")
        lines.append(f"def {path} : List (Action {b}) := [\n  "+",\n  ".join(edges)+"]")
        if item["free"]:
            start = f"num {first} (k+n*{p}) z"
            proof = (f"freeRun {hb} (p:={first}) (path:={path}) (by decide +kernel)\n"
                     "    (by decide +kernel) (by decide +kernel) (by decide +kernel) k n z")
        else:
            start = f"amount {first} k (pad {hb} (n*{p}) z)"
            proof = (f"protectedRun {hb} (p:={first}) (path:={path}) (by decide +kernel)\n"
                     "    (by decide +kernel) (by decide +kernel) k n z")
            keys.append(tag+"_exact")
            lines.append(f"""
theorem {tag}_exact (k m j : Nat) (hj : j*{g} ≤ m) :
    Ordinary.orbit {b} (amount {first} k (Maximum.fill {hb} m)) (j*{p}) =
    amount {first} (k+j*{g}) (Maximum.fill {hb} (m-j*{g})) :=
  pureRun {hb} (p:={first}) (path:={path}) (by decide +kernel) k m j hj""")
        keys.append(tag)
        lines.append(f"""
theorem {tag} (k n : Nat) (z : Word {b}) :
    let x := {start}
    0 < x ∧ (∀ j, j ≤ n → Agree {hb} k x (Ordinary.orbit {b} x (j*{p}))) ∧
    ∀ t, t ≤ n*{p} → Ordinary.orbit {b} x t ≠ Ordinary.rev {b} (Ordinary.orbit {b} x t) :=
  {proof}
""")
    lines.extend("#print axioms "+key for key in keys)
    lines.append("end ReturnFrames\n")
    return "\n".join(lines), ["ReturnFrames."+k for k in keys]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--keep", type=Path)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.keep and not args.lean:
        ap.error("--keep needs --lean")
    data = certificate()
    program, keys = source(data)
    store(DATA, data, args.write)
    if args.write:
        SOURCE.write_text(program)
    else:
        check(SOURCE.read_text() == program, "generated Lean source")
    if args.lean:
        with TemporaryDirectory() as tmp:
            modules = [(name, None) for name in COMMON]+[("ReturnFrames", keys)]
            report, _ = block_replay.verify(args.keep or Path(tmp), modules, keys, DATA)
            store(PROOF, report, args.write)
    print("Verified simultaneous end agreements in bases seven and ten")


if __name__ == "__main__":
    main()
