"""Recover the phase of three decimal growth patterns from three pair sums.

Produce the rank tables used by DecimalPhaseChecks.lean. The Lean kernel
checks each local implication. The trimming algorithm need not be trusted.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

PATTERNS = ("01", "0001", "00001110001")
RISE = list(map(int, "".join(PATTERNS)))
TURN = [1, 0, 3, 4, 5, 2, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 6]
TBL = ROOT/"formal/DecimalPhaseData.lean"
REPORT = ROOT/"results/decimal_phase.json"
PROOF = ROOT/"results/decimal_phase_lean.json"


def column(q, carry):
    """School addition, with one unspecified bit on the high side."""
    hi = []
    for v in reversed(q):
        carry, h = divmod(v+carry, 10)
        hi.append(h)
    if carry:
        hi.append(carry)
    low, r = 0, []
    for v in q:
        low, digit = divmod(v+low, 10)
        r.append(hi.pop()+digit)
    return carry, tuple(r)


def graph(parents, depth):
    rows = {(i, *q, x): set() for i, *q in parents for x in range(int(depth == 1), 19)}
    for v in rows:
        i, *q = v
        for carry in (0, 1):
            e, a = column(q, carry)
            dst = (TURN[i], *a)
            if e == RISE[i] and dst in rows:
                rows[v].add(dst)
    return rows


def rank(g):
    active = set(g)
    sizes = [len(active)]
    scores = {}
    while True:
        outgoing = {v for v in active if g[v] & active}
        incoming = {u for v in active for u in g[v]}
        keep = outgoing & incoming
        if keep == active:
            break
        k = len(sizes)
        check(k <= 15, "score capacity")
        for v in active-keep:
            scores[v] = k-1 if v not in incoming else 31-k
        active = keep
        sizes.append(len(active))
    pad = 15-(len(sizes)-1)
    scores = {v: r+pad if r < 15 else r-pad for v, r in scores.items()}
    scores.update(dict.fromkeys(active, 15))
    for v in g:
        for u in g[v]:
            check(scores[v] < scores[u] or v in active and u in active, "progress")
    return sorted(active), scores, sizes


def index(key):
    x = 0
    for digit in key:
        x = 19*x+digit
    return x


def packed(values):
    """Use distinct residues for the small set of prefixes in a layer."""
    parents = {index(v[:-1]) for v in values}
    mod = len(parents)
    while len({i % mod for i in parents}) != len(parents):
        mod += 1
    n = sum(k << (5*(index(v[:-1]) % mod*19+v[-1])) for v, k in values.items())
    return mod, f'{n:x}'


def generate():
    nodes = [(i,) for i in range(17)]
    body = ["""import HexLiteral

/-! Generated from the three growth words by scripts/decimal_phase.py.
Each digit in a row stores a five-bit rank, with 15 for the surviving
vertices. Only prefixes in the previous layer need distinct rows. -/
namespace DecimalPhase
"""]
    layers, aliases, heads = [], [], []
    for k, label in enumerate(("one", "two", "three"), 1):
        rows = graph(nodes, k)
        nodes, scores, sizes = rank(rows)
        parents = sorted(set(v[:-1] for v in rows))
        mod, data = packed(scores)
        args = "i a b c".split()[:k+1]
        key = "i"
        for arg in args[1:-1]:
            key = f"({key}*19+{arg})"
        body.append(f'def {label}Ranks : Nat := bigHex% "{data}"\n')
        body.append(f"def {label} ({' '.join(args)} : Nat) : Nat :=\n"
                    f"  ({label}Ranks >>> (5*({key}%{mod}*19+{args[-1]}))) % 32\n")
        if k < 3:
            typ = " × ".join(["Nat"]*(k+1))
            entries = ", ".join(str(v) for v in nodes)
            body.append(f"def {label}Live : List ({typ}) :=\n  [{entries}]\n")
        layers.append(dict(depth=k, parents=len(parents), counts=sizes,
                           edges=sum(map(len, rows.values())),
                           survivors=sorted(Counter(v[0] for v in nodes).items())))
        if k == 2:
            seen = defaultdict(list)
            for i, *q in nodes:
                seen[tuple(q)].append(i)
            aliases = [list(q)+seen[q] for q in sorted(seen) if len(seen[q]) > 1]
    lookup = {(a, b, c): i for i, a, b, c in nodes}
    check(len(lookup) == len(nodes) == 173, "ambiguous triple")
    for i in range(17):
        vals = {a for j, a, b, c in nodes if j == i}
        check(len(vals) == 1, "ambiguous first sum")
        heads.append(vals.pop())
    mod, data = packed(lookup)
    body.append(f'def labels : Nat := bigHex% "{data}"\n')
    body.append(f"""-- This label is used only on trajectories covered by the theorem.
def identify (a b c : Nat) : Nat :=
  (labels >>> (5*((a*19+b)%{mod}*19+c))) % 32

end DecimalPhase
""")
    v = (0, 8, 12, 9)
    alt = []
    for _ in range(8):
        alt.append(v)
        targets = rows[v] & set(nodes)
        check(len(targets) == 1, "alternating transition")
        v = targets.pop()
    check(v == alt[0] and len(set(alt)) == 8 == sum(v[0] < 2 for v in nodes), "cycle")
    triples = [list(v) for v in nodes]
    stats = dict(patterns=list(PATTERNS), layers=layers, aliases=aliases, first=heads,
                 triples=triples, alternating=alt)
    return "\n".join(body), json.loads(json.dumps(stats))


MODULES = tuple((
    "CodedLychrel EndpointGrowth DyadicGrowth Ordinary MiddleDigits MiddleFlat "
    "MiddleGrowth MiddleDefect MiddleBound MaximumWord MaximumFactor MaximumTime "
    "MaximumSplit MaximumCross GuardColumns GuardStep GuardReference GuardTime "
    "GuardFirst GuardCopy HexLiteral CopyColumns DecimalPhaseData DecimalPhaseChecks "
    "DecimalPhaseColumns DecimalPhasePath DecimalPhaseLoop DecimalPhase"
).split())
KEYS = ["DecimalPhase."+k for k in (
    "samePhase", "phase", "inside", "alternating", "alternatingInterior", "switch")]


def check_switch():
    """The two-pair ambiguity occurs with actual digits in both orders."""
    examples = []
    for x, starts in ((1006650, (13, 2)), (105021960, (2, 13))):
        words = [str(x)]
        for i in starts:
            n = 11 if i == 13 else 12
            w = words[-1]
            for _ in range(n):
                v = str(int(w)+int(w[::-1]))
                check(len(v)-len(w) == RISE[i], "wrong growth")
                i, w = TURN[i], v
            check(w[:2] == words[0][:2] and w[-2:] == words[0][-2:], "two ends")
            words.append(w)
        examples.append(words)
    return examples


def prove(write):
    from scripts import proof_replay
    with TemporaryDirectory() as tmp:
        data = proof_replay.verify(Path(tmp), MODULES, KEYS)
    text = "\n".join(data.pop("statements"))
    for key in ["DecimalPhase.repeats", "DecimalPhase.follows", "Ordinary.rev", "1006650"]:
        check(key in text, "missing exported statement")
    paths = [ROOT/"formal"/(m+".lean") for m in MODULES]
    data["inputs"] = {str(p.relative_to(ROOT)): proof_replay.replay.digest(p) for p in paths}
    data["theorems"] = KEYS
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--lean", action="store_true")
    args = ap.parse_args()
    code, stats = generate()
    stats["switches"] = check_switch()
    if args.write:
        TBL.write_text(code)
    else:
        check(TBL.read_text() == code, "rank table")
    store(REPORT, stats, args.write)
    print(*(len(r["counts"])-1 for r in stats["layers"]), "rounds")
    print(len(stats["triples"]), "unambiguous triples")
    if args.lean:
        prove(args.write)


if __name__ == "__main__":
    main()
