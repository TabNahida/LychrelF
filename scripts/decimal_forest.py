"""All positive predecessors of the 3,946 decimal three-step returns.

Two C++ counters test both possible earlier widths. Python recovers the
middle profiles, counts the splits and independently checks two local
carry obstructions. With --lean, the whole classification, including the
33,764-digit count, is checked in the kernels.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
from math import prod
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import block_replay, decimal_ancestry as counts, decimal_fibre as f  # noqa: E402
from scripts import decimal_parents as parents, decimal_replay as replay  # noqa: E402
from scripts import verify_catalogue_export as exports  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

d = f.d
large = f.decimal_centers.s.large
MODULE = "DecimalForest"
NAMES = [MODULE+"."+key for key in ("census", "fixedRoots")]
TABLE = ROOT/"results/decimal_forest.json"
OUTPUT = ROOT/"formal"/(MODULE+".lean")
REPORT = ROOT/"results/decimal_forest_lean.json"
OFFSET = 99_999_999
W = d.WIDTH
START = 26931
LENGTH = 10


def sums(x):
    return [int(x[i])+int(x[-1-i]) for i in range(len(x)//2)]


def blocked(qs, shorter):
    """Allow every carry and, in the shifted case, every exposed digit.

    For equal width stop on an interior cut with no final condition.
    For shorter width require the last pair to consume one central digit.
    """
    check(qs and all(0 <= q <= 18 for q in qs), "pair sums")
    states = {(a, h, l) for a in range(10 if shorter else 1)
              for h in (0, 1) for l in (0, 1)}
    for j, q in enumerate(qs):
        nxt = set()
        for first, h, l in states:
            for s in range(19):
                low = (s+l) % 10
                if shorter and first+low != q:
                    continue
                if shorter and j == len(qs)-1:
                    if s % 2 == 0 and (s+l)//10 == h:
                        return False
                    continue
                for u in (0, 1):
                    high = s+u-10*h
                    if 0 <= high <= 9 and (shorter or high+low == q):
                        nxt.add((high if shorter else 0, u, (s+l)//10))
        states = nxt
    return not states


def exterior():
    """The exterior of phase 35, before the 43,622-pair return at phase 36."""
    s = large.DIGITS.read_text().strip()
    text = replay.run("decimal_orbit", s, 35)
    bits, _, word, _ = replay.orbit.parse(text, 35, seed=s)
    check(bits == large.BITS[:35], "phase")
    return word[:W], word[-W:]


def targets():
    frames = [d.DIGITS.read_text().strip()]
    for bit in map(int, d.BITS[:3]):
        x = frames[-1]
        frames.append(d.render(d.parse(x, 10)+d.parse(x[::-1], 10), len(x)+bit, 10))
    return frames


def direct(x):
    return d.parse(x, 10)+d.parse(x[::-1], 10)


def census(frames, head, tail):
    seed = frames[0]
    check(len(head) == len(tail) == W and len(seed) == 2*W+8, "word length")
    check(seed[0]+seed[-1] == "54" and head[0]+tail[-1] == "13", "end digits")
    zero = head+"0"*8+tail
    ref = seed[:W]+"0"*8+seed[-W:]
    check(direct(zero)+OFFSET*10**W == d.parse(ref, 10), "affine offset")
    outer = sums(head+tail)
    hist = Counter(outer[1:])
    scale = min(outer[0], 19-outer[0])*prod(
        min(q+1, 19-q)**n for q, n in hist.items())
    short = outer[START:START+LENGTH]
    check(blocked(short, False) and 9 in outer[:4], "equal width or palindrome")
    numbers = sorted(u for row in f.backward()["classes"] for u in f.splits(row["s"], 8))
    check(len(numbers) == len(set(numbers)) == 3946, "middle count")
    rows, previous, words = [], [], []
    for u in numbers:
        key = OFFSET+u
        ps = f.profile(key, 8)
        if ps is None:
            continue
        vs = sorted(f.splits(key, 8))
        check(vs and all(f.image(v, 8) == key for v in vs), "padded parent splits")
        x = head+f"{vs[0]:08d}"+tail
        y = seed[:W]+f"{u:08d}"+seed[-W:]
        check(direct(x) == d.parse(y, 10), "wrong full image")
        check(blocked(outer[-2:]+list(ps), True), "shorter width")
        rows.append(dict(middle=u, profile=list(ps), representative=vs[0], splits=len(vs)))
        previous.append(x)
        words.append(y)
    check([r["middle"] for r in rows] == [12188121, 37111173, 37388373, 39633693],
          "unexpected targets")
    subtotal = sum(r["splits"] for r in rows)
    check(subtotal == 3487, "parent count")
    check(parents.run(words) == [["0"]*8]*len(words), "two-step predecessor")
    for r, (a, b, c, e) in zip(rows, counts.native(previous), strict=True):
        check(b == e == "0" and a == c and exports.integer(a) == scale*r["splits"],
              "C++ count differs")
    total = scale*subtotal
    # Convert only for the fingerprint, with no changes to Python's process limits.
    digits = d.render(total, 33764, 10)
    check(digits[0] != "0", "decimal length")
    table = dict(width=len(seed), depth=W, fibre=len(numbers), roots=len(numbers)-len(rows),
                 targets=rows, first_sum=outer[0], other_sums=[hist[i] for i in range(19)],
                 equal_width=dict(start=START, pairs=short), shorter_prefix=outer[-2:],
                 fixed_exterior_parents=subtotal, unrestricted_parent_digits=len(digits),
                 leading=digits[:30], sha256=sha256(digits.encode("ascii")).hexdigest(),
                 parents_with_parent=0)
    return table, scale


def source(frames, head, tail, table, scale):
    k = W-1
    left, right, meet = (d.literal(x) for x in (frames[0][:W], frames[0][-W:], frames[3]))
    lines = ["import ParentForest", "",
             "-- Generated by scripts/decimal_forest.py. All large computations use kernel reduction.",
             "namespace "+MODULE,
             "open CenterTransfer ParentForest ParentIndices ParentCounts Ordinary TripleGroup",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 262144",
             "set_option exponentiation.threshold 262144", ""]
    for t, x in enumerate(frames):
        lines += [f"def h{t} : Nat := {d.literal(x[:k])}",
                  f"def l{t} : Nat := {d.literal(x[-k:])}"]
    lines += ["", "def A : Nat := 10*h0+1", "def C : Nat := l0",
              "def B : Nat := "+d.literal(head), "def E : Nat := "+d.literal(tail),
              f'def scale : Nat := bigHex% "{scale:x}"', ""]

    def packed(t):
        x = frames[t]
        return f"fill 10 {k} h{t} l{t} {len(x)-2*k} {int(x[k:-k])}"

    lines += [f"def meet : Nat := {packed(3)}", "",
              f"theorem fibre3 : fibre {W} A C meet := by",
              f"  apply classify (w:={k}) (b:=h1) (d:=l1) (e:=h2) (f:=l2)",
              *["  · unfold legal; decide +kernel"]*3]
    for t in range(3):
        lines += [f"  · exact EndAgreement.sound (by decide) (d:=17) (ns:=[{len(frames[t])}])",
                  "      (by decide +kernel)"]
    lines += ["", f"theorem exterior : Data {W} A C B E := by", "  constructor",
              *["  · unfold legal; decide +kernel"]*2, *["  · decide +kernel"]*3,
              f"  · have ref : orbit 10 (word {W} B E 0) 1 = word {W} A C 0-99999999*10^{W} :=",
              "      EndAgreement.sound (by decide) (d:=17) (ns:=[87252]) (by decide +kernel)",
              "    rw [ref]", "    decide +kernel", ""]
    for i, row in enumerate(table["targets"]):
        u, v = row["middle"], row["representative"]
        lines += [f"theorem count{i} : Exact (word {W} A C {u}) (weight {u}*scale) := by",
                  f"  apply branch (v:={v}) (r:={START}) (k:={LENGTH}) (p:={W-2}) (t:=5)",
                  "    (d:=16) (n:=43625) exterior (by decide) (by decide) (by decide)",
                  "    (by decide) (by decide) (by decide) (by decide +kernel)",
                  "  · unfold ParentBands.safe; decide +kernel", "  · decide +kernel", ""]
    lines += [f"theorem allBranches : ∀ u ∈ ParentIndices.four, Exact (word {W} A C u) (weight u*scale) := by",
              "  intro u hu", "  simp only [ParentIndices.four,List.mem_cons,List.not_mem_nil,or_false] at hu",
              "  rcases hu with rfl|rfl|rfl|rfl", *[f"  · exact count{i}" for i in range(4)], "",
              f"theorem census : summary {W} ({left}) ({right})",
              f'    ({meet}) (bigHex% "{3487*scale:x}") := by',
              f"  rw [show ({left})=A by decide +kernel,show ({right})=C by decide +kernel,",
              f"      show ({meet})=meet by decide +kernel,",
              f'      show (bigHex% "{3487*scale:x}")=3487*scale by decide +kernel]',
              "  exact finish exterior fibre3 allBranches", "",
              "theorem fixedRoots : ∃ xs : List Nat, xs.Nodup ∧ xs.length=3487 ∧",
              f"    ∀ y ∈ xs, ParentBands.root y ∧ orbit 10 y 4=({meet}) := by",
              f"  rw [show ({meet})=meet by decide +kernel]",
              "  exact fixed exterior fibre3 allBranches", "",
              "#print axioms census", "#print axioms fixedRoots", "end "+MODULE, ""]
    return "\n".join(lines)


def verify(folder, frames, scale):
    modules = [(m, None) for m in ("EndAgreement", "OrbitLiteral", "CenterTransfer",
                                   "TripleArithmetic", "TripleKeys", "TripleList", "TripleGroup",
                                   "CenterParents", "ParentBands", "ParentCounts", "ParentIndices",
                                   "ParentForest")]+[(MODULE, NAMES)]
    report, text = block_replay.verify(folder, modules, NAMES, d.DIGITS)
    m = re.search(r"ParentForest\.summary\s+\(OfNat\.ofNat 43622\)"+r"\s+(\d+)"*4, text)
    values = [d.parse(x, 10) for x in (frames[0][:W], frames[0][-W:], frames[3])]
    check(m and [exports.integer(x) for x in m.groups()] == values+[3487*scale],
          "exterior, common image or count")
    report["inputs"][str(large.DIGITS.relative_to(ROOT))] = exports.digest(large.DIGITS)
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", action="store_true")
    p.add_argument("--keep", type=Path)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    if args.keep and not args.lean:
        p.error("--keep requires --lean")
    head, tail = exterior()
    frames = targets()
    table, scale = census(frames, head, tail)
    program = source(frames, head, tail, table, scale)
    if args.write:
        OUTPUT.write_text(program)
    else:
        check(OUTPUT.read_text() == program, "Lean source")
    store(TABLE, table, args.write)
    print("Verified four parented targets, 3,942 roots and the 33,764-digit parent count.",
          flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            report = verify(args.keep or Path(tmp), frames, scale)
        store(REPORT, report, args.write)
        print("Replayed", report["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
