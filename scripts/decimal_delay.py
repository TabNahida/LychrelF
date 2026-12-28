"""Sharp first positive hitting times from one to four decimal sum pairs.

C++ searches over all lengths. This checker only needs one literal
completion per row. It recomputes the universal lower bound by recursive
splitting and verifies the upper bound by ordinary integer addition.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_bounds as db  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ALPHABET = "0123456789ABCDEFGHI"
REPORT = ROOT/"results/decimal_delay.json"
ROWS = ROOT/"results/decimal_delay.txt"
PREFIX = [bytes([a]) for a in range(19)]


def encode(q):
    return "".join(ALPHABET[x] for x in q)


def decode(w):
    return bytes(ALPHABET.index(x) for x in w)


def example(q, middle):
    """Expand one choice of the sum splits with a nonzero leading digit."""
    check(middle and middle[-1] in "_0123456789", "center")
    sums = bytes(q) + decode(middle[:-1])
    left = [max(a-9, int(i == 0)) for i, a in enumerate(sums)]
    right = [a-b for a, b in zip(sums, left)]
    return ("".join(map(str, left)) + middle[-1].strip("_")
            + "".join(map(str, reversed(right))))


def witness(q, middle, t):
    s = example(q, middle)
    check(len(s) >= 2*len(q) and s[0] != "0" and s.isdigit(), "invalid input")
    check(bytes(int(a)+int(b) for a, b in zip(s, s[::-1]))[:len(q)] == q, "sums")
    x = s
    for j in range(1, t+1):
        x = str(int(x)+int(x[::-1]))
        check((x == x[::-1]) == (j == t), f"wrong hit for {s} at {j}")
    return s, x


@lru_cache(maxsize=180000)
def edges(q):
    """Use both place-value polynomials, independently of the column code."""
    a, b, d = 0, 0, 1
    for m in q:
        a, b, d = a*10+m, b+m*d, d*10
    carry, low = divmod(b, d)
    lo = str(low).zfill(len(q))[::-1]
    out = []
    for high in (0, 1):
        u = a+high
        grow = u >= d
        v, z = divmod(u, 10 if grow else 1)
        hi = str(v)
        check(len(hi) == len(q), "high block")
        lock = 2  # 2 allows both high carries on the next step
        if grow and high == 1 and carry == 0 and z == 0:
            lock = 0
        if grow and high == 0 and carry == 1 and z == 9:
            lock = 1
        dest = bytes(ord(x)+ord(y)-96 for x, y in zip(hi, lo, strict=True))
        out.append((hi == lo, dest, lock))
    return tuple(out)


@lru_cache(maxsize=360000)
def safe(q, n, lock=2, free=False):
    if not n:
        return True
    for h, (pal, y, mark) in enumerate(edges(q)):
        if lock != 2 and h != lock:
            continue
        if pal or not safe(y, n-1, 2 if free else mark, free):
            return False
    return True


def depth(q, n):
    """Sufficient prefix depth, including every possible initial extension."""
    if safe(q, n):
        return len(q)
    check(len(q) < 9, "no lower bound for "+encode(q))
    return max(depth(q+d, n) for d in PREFIX)


def verify_row(q, line):
    w, d, h, middle = line.split()
    check(w == encode(q), "missing or disordered row")
    h, d = int(h), int(d)
    check(1 <= d <= h <= 22, "time")
    check(safe(q, d-1, free=True) and not safe(q, d, free=True), "free carry minimum")
    width = depth(q, h-1)
    x, y = witness(q, middle, h)
    return dict(word=w, free=d, first=h, depth=width, start=x, palindrome=y)


def counts(items):
    return {str(k): v for k, v in sorted(items.items())}


def audit(k, lines):
    times, lengths, depths, gaps = Counter(), Counter(), Counter(), Counter()
    worst, longest, deepest = [], [], []
    peak = size = reach = 0
    samples = {}
    for a, tail in product(range(1, 19), product(range(19), repeat=k-1)):
        q = bytes((a, *tail))
        row = verify_row(q, next(lines, ""))
        t, w, d = row["first"], len(row["start"]), row["depth"]
        times[t] += 1
        lengths[w] += 1
        depths[d] += 1
        gaps[t-row["free"]] += 1
        if t > peak:
            peak, worst = t, []
        if w > size:
            size, longest = w, []
        if d > reach:
            reach, deepest = d, []
        if t == peak:
            worst.append(row)
        if w == size:
            longest.append(row)
        if d == reach:
            deepest.append(row["word"])
        if row["word"] in ("7I7", "7I70", "A49", "C39A", "H432"):
            samples[row["word"]] = row
    safe.cache_clear()
    edges.cache_clear()
    return dict(pairs=k, profiles=sum(times.values()), histogram=counts(times),
                depths=counts(depths), improvement=counts(gaps), witness_widths=counts(lengths),
                maximum=peak, slowest=worst, longest=longest, deepest=deepest, samples=samples)


def verify(body):
    lines = iter(body.splitlines())
    result = [audit(k, lines) for k in range(1, 5)]
    check(next(lines, None) is None, "extra rows")
    return dict(catalogues=result)


def leanword(q):
    return "["+",".join(map(str, q))+"]"


@lru_cache(maxsize=None)
def direct(q, lock, n):
    """The three-pair proof uses only the zero-carry half of the rule."""
    return n == 0 or all(not pal and direct(y, mark == 0, n-1)
                         for pal, y, mark in edges(q)[:1 if lock else 2])


class Tree:
    """Each node references only earlier, kernel-checked statements."""

    def __init__(self):
        self.nodes = []
        self.index = {}

    def prove(self, q, lock, n):
        if not n:
            return "done"
        for k in range(1, len(q)+1):
            if direct(q[:k], False, n):
                q, lock = q[:k], False
                break
        old, ref = self.index.get((q, lock), (-1, None))
        if old >= n:
            return ref
        if direct(q, lock, n):
            refs = [self.prove(y, mark == 0, n-1)
                    for _, y, mark in edges(q)[:1 if lock else 2]]
            if lock:
                refs.append("done")
            body = f"fork (n := {n-1}) {refs[0]} {refs[1]} (by decide +kernel)"
        else:
            check(not lock and len(q) < 5, "unproved branch")
            refs = []
            for d in PREFIX:
                v = q+d
                ref = self.prove(v, False, n)
                if self.index.get((v, False)) != (n, ref):
                    ref = f"(weaken {ref} (by decide +kernel))"
                refs.append(ref)
            body = (f"split (fan (P := fun i => Safe ({leanword(q)} ++ [i]) false {n})\n    "
                    +" ".join(refs)+")")
        name = f"s{len(self.nodes)}"
        prop = f"Safe {leanword(q)} {str(lock).lower()} {n}"
        self.nodes.append(f"theorem {name} : {prop} := {body}")
        self.index[q, lock] = n, name
        return name


def programs(body):
    tree = Tree()
    rows = sorted(((int(h), decode(w), z) for w, _, h, z in
                   (s.split() for s in body.splitlines()) if len(w) == 3), reverse=True)
    data = {}
    for h, q, z in rows:
        data[tuple(q)] = h, example(q, z), tree.prove(q, False, h-1)
    check(len(rows) == len(data) == 6498, "incomplete triples")
    direct.cache_clear()
    group, names, proofs = {}, {}, []
    for a in range(1, 19):
        for b in range(19):
            row = sum((data[a, b, c][0]-1)*16**c for c in range(19))
            group[a, b] = row
            name = names[a, b] = f"row{a}_{b}"
            proofs.append(f"theorem {name} : ∀ c, c < 19 → Exact {a} {b} c (entry {row} c) :=\n"
                          f"  fan (P := fun i => Exact {a} {b} i (entry {row} i))")
            for c in range(19):
                t, x, ref = data[a, b, c]
                proofs.append(f"    (certify {t} {x} {ref} (by decide +kernel))")
    book = ("def book : List (List Nat) :=\n  [[],\n" + ",\n".join(
        "   ["+",".join(str(group[a, b]) for b in range(19))+"]" for a in range(1, 19))+"]\n")
    end = book+"""
def delay (a b c : Nat) : Nat :=
  entry ((book.getD a []).getD b 0) c

theorem catalogue : ∀ a, 0 < a → a < 19 → ∀ b, b < 19 → ∀ c, c < 19 →
    Exact a b c (delay a b c) :=
  nonzero (P := fun a => ∀ b, b < 19 → ∀ c, c < 19 → Exact a b c (delay a b c))
"""
    for a in range(1, 19):
        end += (f"    (fan (P := fun b => ∀ c, c < 19 → Exact {a} b c (delay {a} b c))\n      "
                +" ".join(names[a, b] for b in range(19))+")\n")
    end += """
theorem oneNineSix : Exact 7 18 7 10 := catalogue 7 (by decide) (by decide)
  18 (by decide) 7 (by decide)

#print axioms DecimalDelay.catalogue
#print axioms DecimalDelay.oneNineSix

/-- This is a first *positive* hitting time. There is no limit on the
number of digits in the universal part. The witness has six or more. -/
theorem earliest {a b c : Nat} (pos : 0 < a) (ha : a < 19) (hb : b < 19) (hc : c < 19) :
    let t := delay a b c
    1 ≤ t ∧ t ≤ 16 ∧ (t = 16 ↔
      a = 17 ∧ (((b = 8 ∨ b = 17) ∧ (c = 2 ∨ c = 11)) ∨
                (b = 18 ∧ (c = 0 ∨ c = 1 ∨ c = 10)))) ∧
    (∀ x, 0 < x → three x (Ordinary.rev 10 x) = [a,b,c] →
      ∀ j, 0 < j → j < t → Ordinary.orbit 10 x j ≠ Ordinary.rev 10 (Ordinary.orbit 10 x j)) ∧
    ∃ x, 100000 ≤ x ∧ three x (Ordinary.rev 10 x) = [a,b,c] ∧
      Ordinary.orbit 10 x t = Ordinary.rev 10 (Ordinary.orbit 10 x t) := by
  obtain ⟨u,v,z,d,x,s,e,h⟩ := catalogue a pos ha b hb c hc
  refine ⟨u,v,?_,?_,x,s,by rwa [←seen_three],h⟩
  · simpa only [slow, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, or_assoc] using z
  · intro y p sums j pj hj
    apply d y p _ (by simp) j pj (by omega)
    rwa [←seen_three] at sums

/-- The sums of 196 read through the whole word, also shared by 196196. -/
theorem border196 :
    (∀ x, 0 < x → three x (Ordinary.rev 10 x) = [7,18,7] →
        ∀ j, 0 < j → j < 10 → Ordinary.orbit 10 x j ≠ Ordinary.rev 10 (Ordinary.orbit 10 x j)) ∧
    three 196196 (Ordinary.rev 10 196196) = [7,18,7] ∧
    Ordinary.orbit 10 196196 10 = Ordinary.rev 10 (Ordinary.orbit 10 196196 10) := by
  refine ⟨?_,?_,test_ok (by decide +kernel)⟩
  · intro y p sums j pj hj
    have d := oneNineSix.2.2.2.1
    apply d y p _ (by simp) j pj (by omega)
    rwa [←seen_three] at sums
  · rw [Ordinary.rev, ← flip_correct (k:=6) (by decide : 196196 < 10^6)]
    decide +kernel

#print axioms DecimalDelay.earliest
#print axioms DecimalDelay.border196
"""
    post = "end DecimalDelay\n"
    return {
        "DelayTree": ("import DecimalDelay\nnamespace DecimalDelay\nset_option maxHeartbeats 2000000\n"
                      +"\n".join(tree.nodes)+"\n"+post),
        "DelayRows": ("import DelayTree\nimport DecimalWitness\nnamespace DecimalDelay\n"
                      "set_option maxHeartbeats 2400000\n"+"\n".join(proofs)+"\n"+post),
        "DelayCatalogue": "import DelayRows\nnamespace DecimalDelay\n"+end+post,
    }


def proof(body, write):
    from tempfile import TemporaryDirectory
    from scripts import proof_replay as pr
    files = programs(body)
    modules = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
               "MiddleDigits", "MiddleFlat", "MiddleGrowth", "MiddleDefect",
               "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
               "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep",
               "GuardReference", "GuardTime", "GuardFirst", "GuardCopy",
               "CopyColumns", "RunCertificate",
               "DecimalDelay", "DecimalWitness", *files)
    keys = ["DecimalDelay."+s for s in
            ("earliest", "border196", "noReturn", "catalogue", "oneNineSix", "seen_three")]
    for name, code in files.items():
        path = ROOT/"formal"/(name+".lean")
        if write:
            path.write_text(code)
        check(code == path.read_text(), name+" generator")
    with TemporaryDirectory() as tmp:
        report = pr.verify(Path(tmp), modules, keys)
    report["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                        for m in modules}
    store(ROOT/"results/decimal_delay_lean.json", report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="regenerate witnesses with xmake binaries")
    parser.add_argument("--lean", action="store_true", help="replay the complete three-pair proof")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    body = ("".join(db.run("decimal_delay", k) for k in range(1, 5))
            if args.search else ROWS.read_text())
    data = verify(body)
    if args.search and args.write:
        ROWS.write_text(body)
    check(body == ROWS.read_text(), "changed witnesses")
    store(REPORT, data, args.write)
    for r in data["catalogues"]:
        print(r["pairs"], r["profiles"], r["maximum"], r["depths"], flush=True)
    if args.lean:
        proof(body, args.write)


if __name__ == "__main__":
    main()
