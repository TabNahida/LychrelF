"""Sharp reverse depth for the third image of the 43,622-pair decimal return.

The 87,250-digit witness can be rediscovered with --search. The default
replays the actual additions and regenerates both finite graph proofs and
the arbitrary-length theorem. --lean also replays the kernel certificates.
"""
from __future__ import annotations

import argparse
from functools import cache
from hashlib import sha256
from math import prod
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import block_replay, decimal_bounds, decimal_forest, decimal_triple as d  # noqa: E402
from scripts import decimal_replay as replay, verify_catalogue_export as exports  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

DIGITS = ROOT/"results/decimal_history.txt"
REPORT = ROOT/"results/decimal_history_lean.json"
TABLE = ROOT/"results/decimal_history.json"
BACKWARD = "11001001000"
SIDE = (22, 21, 20, 19, 19, 18, 17, 17, 16, 15, 15, 15)
CENTER = (90, 88, 86, 84, 83, 81, 79, 78, 76, 74, 73, 72)
BITS = "100100101"
BITS_LEAN = "["+",".join(BITS)+"]"

MODULES = ("EndAgreement", "OrbitLiteral", "CenterTransfer", "CenterParents", "ParentBands",
           "HistoryCarry", "HistoryChoices", "HistoryNet", "HistoryPath", "HistoryOrbit",
           "HistoryFront", "HistoryCore", "HistoryDepth", "HistoryEnds", "HistoryFrame",
           "HistoryFree", "DecimalHistory")
NAMES = ["History.exclude", "History.ceiling", "HistoryFree.free", "HistoryFree.unique",
         "DecimalHistory.longest"]
MASS_REPORT = ROOT/"results/decimal_history_mass_lean.json"
MASS_MODULES = MODULES[:-1]+("ParentCounts", "HistoryMass", "HistoryDensity")
MASS_NAMES = ["HistoryMass.census", "HistoryMass.amount", "HistoryDensity.family"]


def formal_mass(folder):
    modules = [(m, [name for name in MASS_NAMES if name.startswith(m+".")] or None)
               for m in MASS_MODULES]
    info, _ = block_replay.verify(folder, modules, MASS_NAMES, TABLE)
    return info


def formal(folder, words, seed):
    modules = [(m, NAMES[-1:] if m == MODULES[-1] else None) for m in MODULES]
    info, text = block_replay.verify(folder, modules, NAMES, DIGITS)
    h = re.search(r"DecimalHistory\.Exact\s+(\d+)\s+(\d+)\s+(\d+)", text)
    check(h and [exports.integer(x) for x in h.groups()] ==
          [d.parse(x, 10) for x in (words[0], seed, words[-1])], "reading back exact inputs")
    info["inputs"][str(d.DIGITS.relative_to(ROOT))] = exports.digest(d.DIGITS)
    return info


def ancestry(targets, bits):
    """One representative per target with a prescribed growth history."""
    command = [decimal_bounds.ENGINE/"decimal_reverse_path", bits]
    r = subprocess.run(command, text=True, capture_output=True, input="\n".join(targets)+"\n")
    check(r.returncode == 0, "reverse computation failed "+r.stderr[-300:])
    words = r.stdout.splitlines()
    check(len(words) == len(targets), "incomplete search")
    return words


def compute(word, bits):
    """Recompute the orbit with Python integers and compare the exact final word."""
    check(word.isascii() and word.isdigit() and word[0] != "0", "positive decimal input")
    x = word
    terms = [x]
    for b in bits[::-1]:
        x = d.render(decimal_forest.direct(x), len(x)+int(b), 10)
        check(x[0] != "0", "wrong growth history")
        terms.append(x)
    n = len(bits)
    record = replay.run("decimal_orbit", word, n)
    growth, _, last, _ = replay.orbit.parse(record, n, seed=word)
    check(last == x and growth == bits[::-1] and all(s != s[::-1] for s in terms),
          "different trajectories")
    return terms


def search(goal):
    # Recover a ten-step path. Replace four of its initial additions by five.
    # This also avoids storing the entire eleven-step product simultaneously.
    x, = ancestry([goal], BACKWARD[:-1])
    path = compute(x, BACKWARD[:-1])
    check(path[-1] == goal, "ten-step join")
    y, = ancestry([path[4]], BACKWARD[-5:])
    check(compute(y, BACKWARD[-5:])[-1] == path[4], "replacement join")
    return y


def profile(w, k=None):
    """The final tag is a central digit, an empty seam (10), or an open cut (11)."""
    n = len(w)//2 if k is None else k
    check(0 <= n <= len(w)//2, "overlapping ends")
    q = tuple(int(w[j])+int(w[-j-1]) for j in range(n))
    end = 11 if k is not None else int(w[n]) if len(w)%2 else 10
    return q, end


def pack(values):
    check(all(0 <= z < 65536 for z in values), "field too wide")
    if not any(values):
        return "0"
    digits = "".join(f"{z:04x}" for z in reversed(values)).lstrip("0")
    return f'bigHex% "{digits}"'


class Net:
    """Acyclic graph of possible pair sums. Index zero is the empty language."""
    def __init__(self, tape=None):
        self.rows = [(0, ())]
        self.idx = {self.rows[0]: 0}
        self.root = 0
        if tape is not None:
            q, e = tape
            self.root = self.intern(1 << e, [])
            for x in reversed(q):
                self.root = self.intern(0, [(x, self.root)])

    def intern(self, mask, edges):
        z = (mask, tuple(sorted(set(edges))))
        if z not in self.idx:
            self.idx[z] = len(self.rows)
            self.rows.append(z)
        return self.idx[z]

    def literal(self):
        meta, edges = [], []
        for mask, row in self.rows[1:]:
            meta.extend((mask, len(row), len(edges)))
            edges.extend(x+32*i for x, i in row)
        return f'⟨{len(self.rows)-1},{pack(meta)},{pack(edges)}⟩'


def transition(prev, g, inner):
    """Build predecessor nodes and the table of inclusions checked by Lean.

    The high correction here is biased by one. Enumerate all possible
    pair sums. Lean derives the only possible sum for each outgoing bit.
    """
    s = 10**g
    out = Net()
    table = [0]*(2*(s+1)*(len(prev.rows)-1))

    @cache
    def extend(i, a, c):
        mask, arcs = row(i, a, c, False)
        z = out.intern(mask, arcs)
        table[2*((s+1)*(i-1)+a)+c] = z+1
        return z

    def row(i, a, c, lead):
        tail, edges = prev.rows[i]
        end = tail & (1 << 11)
        if g == 0:
            if a+c == 1:
                end |= tail & (1 << 10)
            for d0 in range(10):
                z = 2*d0+10*(a-1)+c
                if 0 <= z < 10 and tail >> z & 1:
                    end |= 1 << d0
        elif 1 <= a+c <= 10 and tail >> (a+c-1) & 1:
            end |= 1 << 10
        nxt = []
        for p, child in edges:
            if g == 1 and prev.rows[child][0] >> 10 & 1:
                for d0 in range(10):
                    z = 2*d0+10*(a-1)+c
                    if 0 <= z < 100 and z//10+z%10 == p:
                        end |= 1 << d0
            for q in range(19):
                v, low = divmod(q+c, 10)
                high = p-low
                u = q+10*a-9-s*high
                if lead and (not q or (g == 1 and high != 1)):
                    continue
                if 0 <= high < 10 and 0 <= u <= s:
                    j = extend(child, u, v)
                    if j:
                        nxt.append((q, j))
        return end, nxt

    if inner:
        mask, arcs = 0, []
        for a in range(s+1):
            for c in range(2):
                m, r = row(prev.root, a, c, False)
                mask |= m
                arcs.extend(r)
        out.root = out.intern(mask, arcs)
    else:
        out.root = out.intern(*row(prev.root, 1, 0, True))
    return out, table


def step(prev, g, inner, base):
    out, table = transition(prev, g, inner)
    lit = out.literal()
    tag = base+str(g)
    if inner:
        claim = f'(allN {10**g+1} fun a => allN 2 fun c => p{tag}.row false {prev.root} {out.root} a c)'
    else:
        claim = f'p{tag}.row true {prev.root} {out.root} 1 0'
    src = f"""def t{tag} : Net := {lit}
def p{tag} : Pass := ⟨t{base},t{tag},{g},{pack(table)}⟩
"""
    size = len(prev.rows)-1
    chunk = 96 if g else 180

    # Keep each kernel reduction small. Concatenate adjacent verified ranges.
    def proof(lo, n):
        nonlocal src
        if n <= chunk:
            h = f"chunk{tag}_{lo}"
            src += f"theorem {h} : p{tag}.chunk {lo} {n}=true := by decide +kernel\n"
            return h
        a = n//2
        return f"(combine (i:={lo}) (a:={a}) (b:={n-a}) {proof(lo, a)} {proof(lo+a, n-a)})"

    if size > chunk:
        term = proof(0, size)
        by = f"by\n  exact ⟨valid {term},by decide +kernel⟩"
    else:
        by = "by decide +kernel"
    src += f"""theorem ok{tag} : p{tag}.check=true ∧ {claim}=true := {by}
theorem edge{tag} : {"Inner" if inner else "Outer"} t{base} t{tag} {g} {prev.root} {out.root} :=
  {"inside" if inner else "outside"} p{tag} ok{tag}

"""
    return out, src


def trace(t):
    q, e = t
    v = f"(.stop {e})"
    for a in reversed(q):
        v = f"(.pair {a} {v})"
    return v


def build(p, inner):
    k = (len(p)-73)//2
    start = profile(p[k:k+73]) if inner else profile(p, 15)
    first = Net(start)
    base = "C" if inner else "E"
    title = "HistoryCore" if inner else "HistoryFront"
    header = f"""import HistoryPath
import HexLiteral

/-! Generated by scripts/decimal_history.py. Check inclusion on every used
state and both possible next low carries, including the terminal cases. -/
namespace {title}
open History
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option exponentiation.threshold 262144

def observed : Tape := {trace(start)}
def t{base} : Net := {first.literal()}
theorem initial : t{base}.reads observed {first.root} := by
  apply Net.sound
  decide +kernel

"""
    buf = [header]

    def outer(t, key):
        if key == "E"+BITS:
            return ["intro t bs _ _ _", "exact ⟨bs,rfl⟩"]
        check(len(key) <= 11, "unexcluded outer history")
        result = [f"refine fork (n:={11-len(key)}) edge{key}0 edge{key}1 ?_ ?_"]
        for g in (0, 1):
            r, s = step(t, g, False, key)
            buf.append(s)
            here = outer(r, key+str(g)) if r.root else ["exact dead"]
            result.append("· "+here[0])
            result.extend("  "+line for line in here[1:])
        return result

    theorem = "theorem result {bs : List Nat}"
    if inner:
        r = first
        key = base
        lines = []
        for g in map(int, BITS):
            r, s = step(r, g, True, key)
            buf.append(s)
            key += str(g)
            lines.append(f"apply reject edge{key}")
        check(not r.root, "central history still admissible")
        lines.append("exact closed")
        buf.append(f"theorem blocked : Deny tC {first.root} {BITS_LEAN} := by\n")
        buf.extend("  "+line+"\n" for line in lines)
        buf.append(f"\n{theorem} (h : Way false ({BITS_LEAN}++bs) observed) : False :=\n  blocked _ bs initial h\n")
    else:
        lines = outer(first, base)
        buf.append(f"theorem forced : Force tE {first.root} 11 (fun xs => ∃ rest, xs={BITS_LEAN}++rest) := by\n")
        buf.extend("  "+line+"\n" for line in lines)
        buf.append(f"\n{theorem} (h : Way true bs observed) (n : bs.length=11) :\n    ∃ rest, bs={BITS_LEAN}++rest := forced _ bs initial h n\n")
    buf.append(f"end {title}\n")
    return "".join(buf)


def frame_source(rows):
    frames = [(len(h), int(h), int(t), len(m), int(m)) for h, m, t in rows]
    lines = [
        "import HistoryFrame", "",
        "/-! Generated by scripts/decimal_history.py. The blocks between the",
        "two ends and the central word are independent and can contain zeros. -/",
        "namespace HistoryFree",
        "open History CenterParents CenterTransfer Ordinary",
        "set_option maxHeartbeats 1800000", "",
    ]
    for k, (w, a, b, m, z) in enumerate(frames):
        lines.append(f"def f{k} : Frame := ⟨{w},{a},{b},{m},{z}⟩")
    lines += [
        "", "theorem route {x p : Nat} (h0 : f0.atWord p x) :",
        "    Mark (p+10) (orbit 10 x 10) ∧ ∀ t, t≤11 → orbit 10 x t ≠ rev 10 (orbit 10 x t) := by",
    ]
    for k in range(11):
        g = frames[k+1][3]+2-frames[k][3]
        lines += [
            f"  have h{k+1} : f{k+1}.atWord (p+{k+1}) (orbit 10 x {k+1}) :=",
            f"    Frame.step (g:={g}) h{k} (by unfold Frame.transition legal; decide +kernel)",
        ]
    lines += [
        "  constructor",
        "  · refine ⟨h10.1.proper,h10.1.front_ok.trans ?_,?_⟩",
        "    · rfl",
        "    · change full f10.m (center (p+10) f10.m (orbit 10 x 10)) = _",
        "      rw [h10.2]", "      rfl",
        "  · intro t l",
        "    have : "+" ∨ ".join(f"t={i}" for i in range(12))+" := by omega",
        "    rcases this with "+"|".join(["rfl"]*12),
    ]
    for k in range(12):
        lines.append(f"    · exact Frame.unequal h{k} (by unfold Frame.active; decide +kernel)")
    lines += [
        "", "def seed (r u v : Nat) := f0.insert r u v", "",
        "theorem free (r u v : Nat) (hu : u<10^r) (hv : v<10^r) :",
        "    let x := seed r u v",
        "    proper (134+2*r) x ∧",
        "    (∀ t, t≤11 → orbit 10 x t ≠ rev 10 (orbit 10 x t)) ∧",
        "    ∀ t, t≤11 → ∀ z d, orbit 10 z d = orbit 10 x t → d≤t := by",
        "  have initial : f0.atWord (f0.w+r) (seed r u v) :=",
        "    Frame.initial (by unfold legal; decide +kernel) (by decide +kernel) hu hv",
        "  obtain ⟨mark,neq⟩ := route initial",
        "  refine ⟨?_,neq,fun _ l _ _ e => maximal mark l e⟩",
        "  rw [show 134+2*r=f0.w+r+f0.m+(f0.w+r) by change 134+2*r=22+r+90+(22+r); omega]",
        "  exact initial.1.proper", "",
        "theorem unique {r u v i j : Nat} (hv : v<10^r) (hj : j<10^r)",
        "    (eq : seed r u v = seed r i j) : u=i ∧ v=j := by",
        "  unfold seed Frame.insert at eq",
        "  have e := CenterTransfer.injective (by decide : 1<10) eq",
        "  unfold fill at e",
        "  have rem := congrArg (· % 10^r) e",
        "  rw [Nat.mul_comm _ (10^r),Nat.mul_add_mod,Nat.mul_comm _ (10^r),Nat.mul_add_mod,",
        "    Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hj] at rem",
        "  subst j",
        "  have l := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0<10)) (Nat.add_right_cancel e)",
        "  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) (Nat.add_right_cancel l),rfl⟩",
        "", "#print axioms free", "#print axioms unique", "end HistoryFree", "",
    ]
    return "\n".join(lines)


def source_large(words, seed, early):
    width = (len(words[0])-90)//2
    a, b, c = (d.literal(z) for z in [words[0], seed, words[-1]])
    ns, ms = ([len(z) for z in orbit[:-1]] for orbit in (words, early))
    return f"""import HistoryFree

/-! Generated by scripts/decimal_history.py. Both calculations use ordinary
reverse addition, including through every width change. -/
namespace DecimalHistory
open History HistoryFree CenterTransfer CenterParents Ordinary
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option exponentiation.threshold 262144

def Exact (x s j : Nat) : Prop :=
  0 < x ∧ orbit 10 s 3 = j ∧ orbit 10 x 11 = j ∧
  (∀ z d, orbit 10 z d = j → d≤11) ∧
  (∀ t, t≤11 → orbit 10 x t ≠ rev 10 (orbit 10 x t))

theorem longest : Exact ({a})
    ({b})
    ({c}) := by
  have frames : f0.atWord {width} ({a}) := by
    refine ⟨⟨by decide +kernel,?_,?_,?_⟩,?_⟩
    · unfold legal; decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  obtain ⟨mark,safe⟩ := route frames
  have meet : orbit 10 ({a}) 11 = ({c}) :=
    EndAgreement.sound (by decide) (d:=17) (ns:={ns}) (by decide +kernel)
  have old : orbit 10 ({b}) 3 = ({c}) :=
    EndAgreement.sound (by decide) (d:=17) (ns:={ms}) (by decide +kernel)
  refine ⟨by decide +kernel,old,meet,?_,safe⟩
  exact fun _ _ e => upper mark (e.trans meet.symm)

#print axioms longest
end DecimalHistory
"""


def rows_for(words):
    rows = []
    for w, width, m in zip(words, SIDE, CENTER, strict=True):
        p = (len(w)-m)//2
        check(len(w) == p+m+p and p >= width, "invalid central slice")
        rows.append((w[:width], w[p:p+m], w[-width:]))
    return rows


def cluster(rows, words, early):
    h, m, t = rows[0]
    center = profile(rows[10][1])
    outside = profile(words[10], 15)
    gap = (len(words[0])-len(m))//2-len(h)
    check(len(h) == len(t) == 22 and len(m) == 90 and gap == 43558, "free blocks")
    # Recompute the masks on the shortest (empty-gap) example using whole integers.
    short = compute(h+m+t, BACKWARD)
    check(rows_for(short) == rows, "compressed witness")
    check(words[-1] == early[3], "three-step target")
    check(words[8] != early[0], "unexpected earlier join")
    # A fixed profile of a full even word has a product of independent split counts.
    def choices(q):
        return min(q[0], 19-q[0])*prod(10-abs(p-9) for p in q[1:])
    q, _ = profile(words[0])
    check(q[0] == 1 and words[1][0] == "2", "leading sum")
    total = d.render(choices(q), 26781, 10)
    check(total[0] != "0", "number of digits")
    starts = choices(profile(h+m+t)[0])
    return dict(steps=len(BACKWARD), backward=BACKWARD, via_three=len(early)-1,
                start=len(words[0]), join=len(words[-1]), gap=gap,
                first_digits=h, middle=m, last_digits=t, split_factor=starts,
                outer=list(outside[0]), inner=list(center[0]), center=center[1],
                forced_prefix=BITS, terms=[sha256(s.encode()).hexdigest() for s in words],
                siblings=dict(digits=len(total), leading=total[:30],
                              sha256=sha256(total.encode()).hexdigest()))


def check_sources(words, early, write):
    rows = rows_for(words)
    store(TABLE, cluster(rows, words, early), write)
    seed = early[0]
    for name, source in (("HistoryFront", build(words[10], False)),
                         ("HistoryCore", build(words[10], True)),
                         ("HistoryFree", frame_source(rows)),
                         ("DecimalHistory", source_large(words, seed, early))):
        path = ROOT/"formal"/(name+".lean")
        if write:
            path.write_text(source)
        else:
            check(path.read_text() == source, "different generated module "+name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--keep", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.keep and not args.lean:
        parser.error("--keep requires --lean")
    early = decimal_forest.targets()
    if args.search:
        x = search(early[3])
        if args.write:
            DIGITS.write_text(x+"\n")
        else:
            check(DIGITS.read_text() == x+"\n", "different search result")
    words = compute(DIGITS.read_text().strip(), BACKWARD)
    check_sources(words, early, args.write)
    print("Verified eleven additions, the common endpoint and both local certificates.", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            folder = args.keep or Path(tmp)
            info = formal(folder, words, early[0])
            store(REPORT, info, args.write)
            print("Replayed", info["declarations_checked"], "declarations.", flush=True)
            mass = formal_mass(folder/"mass")
            store(MASS_REPORT, mass, args.write)
            print("Replayed", mass["declarations_checked"], "declarations for the count.")


if __name__ == "__main__":
    main()
