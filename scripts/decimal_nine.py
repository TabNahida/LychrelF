"""Check two graphs of ninth predecessors of a pair of copies of T^9(196).

The C++ engine discovers reachable modes and supplies a positive vector.
Here every claimed transition is checked in the opposite direction, every
weight is recomputed, and finite entry counts and growth are checked using
integers. No trust in reachability, maximality or a numerical eigenvalue.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from hashlib import sha256
import lzma
from math import prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_pell as pell  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ENGINE = ROOT/"build/native/decimal_nine"
ARCHIVE = ROOT/"results/decimal_nine.txt.xz"
REPORT = ROOT/"results/decimal_nine.json"

# parity: entry depth, numerator, denominator, exponent numerator / 200
PARAMS = {0: (21, 17, 1, 123), 1: (14, 1623, 100, 121)}
OUTER = {0: (9, 12, 6, 9, 1, 9, 8, 9), 1: (5, 1, 4, 17, 14, 10, 8, 8)}
START = {0: 1143976384281064, 1: 1143976384281026}
B = 10**30


@dataclass(frozen=True)
class Node:
    lower: int
    modes: tuple[int, ...]
    centre: tuple[int, int] | None
    edges: tuple[tuple[int, int], ...]


def parse(raw):
    lines = iter(raw.splitlines())
    graphs = {}
    for parity in PARAMS:
        bit, size = map(int, next(lines).split())
        check(parity == bit and 0 < size < 10000, "wrong parity or size")
        nodes = []
        for _ in range(size):
            v, x, digit, k, *row = map(int, next(lines).split())
            check(1 <= k <= len(row) and (len(row)-k) % 2 == 0, "bad row size")
            modes = tuple(row[:k])
            edges = tuple(zip(row[k::2], row[k+1::2]))
            centre = None if (x, digit) == (0, -1) else (x, digit)
            nodes.append(Node(v, modes, centre, edges))
        graphs[parity] = nodes
    check(next(lines, None) is None, "extra rows")
    return graphs


def fields(x):
    for _ in range(9):
        x, field = divmod(x, 64)
        delay, carry = divmod(field, 4)
        yield carry % 2, carry // 2, delay-1


def edge(x, y, q):
    """Does adding one pair of sum q take this inner mode y to mode x?"""
    for (a, b, h), (c, d, k) in zip(fields(x), fields(y)):
        # The carry d is prescribed by the inner mode.
        low = q+a-10*c
        high = q+d-10*b
        if not (0 <= low <= 9 and 0 <= high <= 9):
            return False
        if k != (-1 if h == -1 else high):
            return False
        q = low+(high if h == -1 else h)
    return q == 0


def literal(parity, x, digit, *, zero=True):
    """Return the equal-width remainders before prepending pending digits."""
    check(0 <= digit < 10**parity, "bad centre")
    word = str(digit) if parity else ""
    rows = []
    for a, b, h in fields(x):
        v = int(word or 0)+int(word[::-1] or 0)+a-b*10**len(word)
        check(0 <= v < 10**len(word), "bad centre carry")
        tail = str(v).zfill(len(word)) if word else ""
        rows.append([int(t) for t in tail])
        word = ("" if h == -1 else str(h))+tail
    if zero:
        check(not word.strip("0"), "nonzero end")
    return rows


def weight(q, leading=False):
    return sum(0 <= q-i <= 9 for i in range(int(leading), 10))


def outer_weight(parity):
    return prod(weight(q, j == 0) for j, q in enumerate(OUTER[parity]))


def multiply(nodes, vector):
    costs = [weight(q) for q in range(19)]
    return [sum(costs[q]*vector[k] for q, k in node.edges) for node in nodes]


def inspect(parity, nodes):
    d, p, b, alpha = PARAMS[parity]
    check(nodes[0].modes == (START[parity],), "unexpected entry mode")
    for node in nodes:
        modes = node.modes
        check(modes and tuple(sorted(set(modes))) == modes, "bad subset")
        for x in modes:
            check(0 <= x < 64**9 and all(h <= 9 for a, z, h in fields(x)), "bad mode")
        if node.centre is not None:
            x, digit = node.centre
            check(x in modes, "foreign centre")
            literal(parity, x, digit)
        prior = -1
        for q, k in node.edges:
            check(prior < q < 19 and 0 <= k < len(nodes), "unordered or invalid edge")
            prior = q
            for y in nodes[k].modes:
                check(any(edge(x, y, q) for x in modes), "missing predecessor")

    # The accepting vector counts just one successful centre at each marked
    # node. At every level the outer sum separates disjoint sets of inputs.
    levels = [[int(u.centre is not None) for u in nodes]]
    for _ in range(d):
        levels.append(multiply(nodes, levels[-1]))
    v = [u.lower for u in nodes]
    check(all(0 < x <= y for x, y in zip(v, levels[-1])), "bad entry estimate")
    av = multiply(nodes, v)
    check(all(b*x >= p*y for x, y in zip(av, v)), "bad growth estimate")
    initial = v[0]*outer_weight(parity)
    width = 16+parity+2*d
    check(p**200 >= b**200*10**(2*alpha), "rate conversion")
    check(initial**200 >= 10**(width*alpha-1600), "entry conversion")
    check(all(max(level) < B for level in levels), "packing overflow")
    levels[-1] = v
    return levels


def witness(parity, nodes, pairs):
    """Choose one word, with canonical first digit, from the root language."""
    levels = [[int(u.centre is not None) for u in nodes]]
    for _ in range(pairs):
        levels.append(multiply(nodes, levels[-1]))
    check(levels[-1][0] > 0, "no path of this length")
    totals = list(OUTER[parity])
    i = 0
    for r in range(pairs-1, -1, -1):
        q, i = next((q, k) for q, k in nodes[i].edges if levels[r][k])
        totals.append(q)
    mid = str(nodes[i].centre[1]) if parity else ""
    return ("".join(str(min(9, q)) for q in totals)+mid+
            "".join(str(max(0, q-9)) for q in reversed(totals)))


def replay(word):
    x = int(word)
    check(str(x) == word, "noncanonical start")
    y = 196
    for _ in range(9):
        check(str(x) != str(x)[::-1], "early palindrome")
        x += int(str(x)[::-1])
        y += int(str(y)[::-1])
    distance = len(word)-3-len(word) % 2
    check(x == y*(10**distance+1), "wrong ninth iterate")
    return str(x)


def summary(raw, graphs):
    out = []
    for parity, nodes in graphs.items():
        levels = inspect(parity, nodes)
        d, p, b, alpha = PARAMS[parity]
        example = witness(parity, nodes, d)
        for j in range(1, 5):
            replay(witness(parity, nodes, d+j))
        v = levels[-1]
        out.append(dict(parity=parity, first_width=len(example), outer_sums=OUTER[parity],
                        outer_weight=outer_weight(parity), nodes=len(nodes),
                        edges=sum(len(n.edges) for n in nodes), centres=sum(levels[0]),
                        pairs=d, root_lower=v[0], initial_lower=v[0]*outer_weight(parity),
                        multiplier=[p, b], exponent=[alpha, 200], loss=8,
                        minimum_slack=min(b*x-p*y for x, y in zip(multiply(nodes, v), v)),
                        start=example, ninth=replay(example)))
    return dict(graph_sha256=sha256(raw).hexdigest(), graphs=out)


# The balanced conjunction gives each vertex a short membership proof.
# Its size has no bearing on the arithmetic validity of a row.
def bundle(words, sep=" ∧ "):
    if len(words) == 1:
        return words[0]
    k = len(words)//2
    l, r = ("(", ")") if sep != "," else ("⟨", "⟩")
    return l+bundle(words[:k], sep)+sep+bundle(words[k:], sep)+r


def index(m, i):
    if m == 1:
        return ""
    k = m//2
    return ".1"+index(k, i) if i < k else ".2"+index(m-k, i-k)


def base_proof(j, parity, centre):
    if centre is None:
        return "(none _ (by decide +kernel))"
    u, k = centre
    word = [k] if parity else []
    out = literal(parity, u, k)
    return f"(base n{j} {u} {word} {out} (by decide +kernel))".replace(", ", ",")


def programs(parity, nodes, size=160, *, ratio=None):
    d, p, b, _ = PARAMS[parity]
    levels = inspect(parity, nodes)
    if ratio is not None:
        p, b = ratio
        check(p > 0 and b > 0 and all(b*x >= p*y for x, y in
              zip(multiply(nodes, levels[-1]), levels[-1])), "unsupported growth rate")
    stem = "NineOdd" if parity else "NineEven"
    goal = f"Closed {parity} {d} {p} {b} inside"

    def module(parent, lines):
        header = [f"import {parent}", f"namespace Nine.{stem}",
                  "set_option maxHeartbeats 30000000", "set_option maxRecDepth 8192"]
        return "\n".join(header+lines+[f"end Nine.{stem}", ""])

    bodies = []
    for i, node in enumerate(nodes):
        z = sum(level[i]*B**j for j, level in enumerate(levels))
        bodies.append(f"def n{i} : Node := ⟨{list(node.modes)},{z}⟩")
    chunks = [list(range(i, min(i+size, len(nodes)))) for i in range(0, len(nodes), size)]
    for j, chunk in enumerate(chunks):
        body = bundle([f"P n{i}" for i in chunk])
        bodies.append(f"def g{j} (P : Node → Prop) : Prop :=\n  {body}")
    groups = bundle([f"g{j} P" for j in range(len(chunks))])
    bodies.append(f"def allNodes (P : Node → Prop) : Prop :=\n  {groups}")
    bodies.append("def inside (x : Node) := ∀ P : Node → Prop, allNodes P → P x")
    for j, chunk in enumerate(chunks):
        for pos, i in enumerate(chunk):
            path = index(len(chunks), j)+index(len(chunk), pos)
            bodies.append(f"theorem m{i} : inside n{i} := fun _ h => h{path}")
    parent = stem+"Nodes"
    yield parent, module("NineRate", bodies)

    for j, chunk in enumerate(chunks):
        bodies = []
        for i in chunk:
            node = nodes[i]
            edges = "["+",".join(f"({q},n{k})" for q, k in node.edges)+"]"
            member = "trivial"
            for q, k in reversed(node.edges):
                member = f"⟨m{k},{member}⟩"
            start = base_proof(i, parity, node.centre)
            bodies.append(f"theorem r{i} : {goal} n{i} :=\n"
                          f"  certify {edges} {start} {member} (by decide +kernel)")
        proof = bundle([f"r{i}" for i in chunk], ",")
        bodies.append(f"theorem ok{j} : g{j} ({goal}) :=\n  {proof}")
        name = f"{stem}Part{j}"
        yield name, module(parent, bodies)
        parent = name

    proof = bundle([f"ok{j}" for j in range(len(chunks))], ",")
    yield stem, module(parent, [
        f"theorem closed : allNodes ({goal}) :=\n  {proof}",
        f"theorem root : n0.states=[{START[parity]}] := rfl",
        f"theorem bound (n : Nat) : {p}^n*{nodes[0].lower} ≤ "
        f"{b}^n*count ({parity}+2*{d}+2*n) n0 :=\n"
        f"  rate (R:=inside) (r:={parity}) (d:={d}) (p:={p}) (b':={b})\n"
        "    (fun _ h => h _ closed) n n0 m0"
    ])


MODULES = pell.MODULES[:pell.MODULES.index("PellLengths")+1]+(
    "PaddedLevels", "NineStep", "NineCount", "NineRate", "NineFrame",
    "NineEntry", "NinePower", "NineOrbit")
PROOF = ROOT/"results/decimal_nine_lean.json"
CHECKPOINT = "NineCheckpoint"
CHECKPOINTS = ("SeparatedCheckpoint", CHECKPOINT)
KEYS = """
    NineDecimal.all_widths NineDecimal.spaced NineDecimal.padding
    NineDecimal.even NineDecimal.odd NineDecimal.matching
    NineDecimal.checkpoint NineDecimal.from100 NineDecimal.at_width Separated.checkpoint
    Nine.together Nine.sync Nine.enter Nine.lift Nine.weighted Nine.rate
""".split()

FINAL = """import NineOrbit
import NineOdd
import NineEven

namespace NineDecimal
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open Nine
open Ordinary (orbit)
open PellMiddle (tally)
open PellLengths (match196 avoids)
open DecimalDelay.Padded196 (Clear)
variable {L k t : Nat}

theorem even (n : Nat) : 10^(123*(58+2*n)/200-8) ≤
    tally (58+2*n) (reaches (47+2*n)) :=
  from_even NineEven.root NineEven.bound n

theorem odd (n : Nat) : 10^(121*(45+2*n)/200-8) ≤
    tally (45+2*n) (reaches (33+2*n)) :=
  from_odd NineOdd.root NineOdd.bound n

private theorem shortEven (n : Nat) (lo : 13 ≤ n) (hi : n ≤ 21) : bound (2*n+16) := by
  have m : ∀ i ∈ List.range 22, 13 ≤ i →
      10^exponent (2*i+16) ≤ 7938000*entry i NineEven.n0 := by decide +kernel
  have a := first (R:=NineEven.inside) (r:=0) (d:=21) (p:=17) (b':=1)
    (fun _ h => h _ NineEven.closed) n hi NineEven.n0 NineEven.m0
  rw [Nat.zero_add] at a
  have z := even_copies NineEven.root (2*n)
  rw [show 2*n+5 = gap (2*n+16) by unfold gap; omega] at z
  exact Nat.le_trans (m n (List.mem_range.mpr (by omega)) lo)
    (Nat.le_trans (Nat.mul_le_mul_left _ a) z)

private theorem shortOdd (n : Nat) (lo : n=6 ∨ 8 ≤ n) (hi : n ≤ 14) :
    bound (1+2*n+16) := by
  have m : ∀ i ∈ List.range 15, i=6 ∨ 8 ≤ i →
      10^exponent (1+2*i+16) ≤ 364500*entry i NineOdd.n0 := by decide +kernel
  have a := first (R:=NineOdd.inside) (r:=1) (d:=14) (p:=1623) (b':=100)
    (fun _ h => h _ NineOdd.closed) n hi NineOdd.n0 NineOdd.m0
  have z := odd_copies NineOdd.root (1+2*n)
  rw [show 1+2*n+4 = gap (1+2*n+16) by unfold gap; omega] at z
  exact Nat.le_trans (m n (List.mem_range.mpr (by omega)) lo)
    (Nat.le_trans (Nat.mul_le_mul_left _ a) z)

theorem spaced (s : ready L) :
    10^exponent L ≤ tally L (reaches (gap L)) := by
  by_cases a : 58 ≤ L ∨ (45 ≤ L ∧ L%2=1)
  · exact combine even odd a
  unfold ready at s
  change bound L
  by_cases h : L%2=0
  · let n := (L-16)/2
    have e : L=2*n+16 := by unfold n; omega
    rw [e]; exact shortEven n (by omega) (by omega)
  · let n := (L-17)/2
    have e : L=1+2*n+16 := by unfold n; omega
    rw [e]; exact shortOdd n (by omega) (by omega)

theorem matching (s : ready L) (room : PellFront.W (orbit 10 196 t) ≤ L-3-L%2) :
    10^exponent L ≤ tally L (match196 t) :=
  repeated (spaced s) room

theorem all_widths (s : 41 ≤ L) (room : PellFront.W (orbit 10 196 t)+4 ≤ L) :
    10^(121*L/200-8) ≤ tally L (match196 t) := by
  apply Nat.le_trans _ (matching (by unfold ready; omega) (by omega))
  apply Nat.pow_le_pow_right (by decide)
  unfold exponent
  split <;> omega

theorem padding (s : ready L) (size : 2*k+6 ≤ L) (ok : Clear k t) :
    10^exponent L ≤ tally L (avoids t) :=
  padded (spaced s) s size ok

end NineDecimal
"""


def proof(folder, raw, graphs, write):
    from scripts import proof_replay as pr
    kernel = pr.replay.Kernels(folder)
    sources, generated = {}, {}
    for name in MODULES:
        path = ROOT/"formal"/(name+".lean")
        (folder/path.name).write_bytes(path.read_bytes())
        kernel.compile(name)
        sources["formal/"+path.name] = pr.replay.digest(path)

    def compile_source(name, source):
        path = folder/(name+".lean")
        path.write_text(source)
        generated[path.name] = pr.replay.digest(path)
        print("Compiling", name, flush=True)
        kernel.compile(name)

    for parity in PARAMS:
        for name, source in programs(parity, graphs[parity]):
            compile_source(name, source)
    compile_source("NineDecimal", FINAL)
    for name in CHECKPOINTS:
        path = ROOT/"formal"/(name+".lean")
        (folder/path.name).write_bytes(path.read_bytes())
        kernel.compile(name)
        sources["formal/"+path.name] = pr.replay.digest(path)
    data = pr.verify_export(kernel, CHECKPOINT, KEYS)
    data.update(inputs=sources, programs=generated, graph_sha256=sha256(raw).hexdigest())
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--verify", action="store_true", help="also regenerate both graphs in C++")
    group.add_argument("--lean", action="store_true", help="regenerate and check the full proof")
    ap.add_argument("--write", action="store_true")
    opt = ap.parse_args()
    if opt.verify:
        raw = subprocess.check_output([ENGINE])
        if not opt.write:
            check(raw == lzma.decompress(ARCHIVE.read_bytes()), "native output differs")
    else:
        raw = lzma.decompress(ARCHIVE.read_bytes())
    graphs = parse(raw)
    if opt.lean:
        with TemporaryDirectory() as tmp:
            proof(Path(tmp), raw, graphs, opt.write)
        return
    data = summary(raw, graphs)
    if opt.verify and opt.write:
        ARCHIVE.write_bytes(lzma.compress(raw))
    store(REPORT, data, opt.write)
    for row in data["graphs"]:
        print(row["first_width"], row["nodes"], row["edges"], row["initial_lower"])


if __name__ == "__main__":
    main()
