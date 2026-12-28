"""Decimal palindromes reaching the common target of the nine-round families.

Read one position at each end across all time steps. A bottom sum must
be even for a palindromic input. The second weight counts parents of those
palindromes. The native solver checks concrete instances by another method.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
import json
from math import prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_basin as basin, decimal_halves as hal  # noqa: E402
from scripts import proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_branching.json"
# The order is backwards from the common target towards an ancestor.
GROWTH = "010001000"


@cache
def splits(g, total, outer):
    """Peel a pair when the output sum is known but its split is free."""
    return [(x, total-x) for x in range(max(total-9, 0), min(total, 9)+1)
            if not outer or total-x and (not g or total-x == 1)]


@cache
def feed(g, a, c, low, high, outer):
    """For a literal pair there are at most two choices for the low carry."""
    scale = 10**g
    result = []
    for carry in range(2):
        q = low+10*carry-c
        h = q+10*a-scale*high
        if int(outer) <= q <= 18 and -1 <= h < scale:
            result.append((q, h, carry))
    return result


@cache
def extensions(bits, state, low, high, outer):
    """Each link uses the previous input sum as its output sum."""
    if outer and bits[0] and high != 1:
        return []
    moves = [((a, c), q) for q, a, c in feed(bits[0], *state[:2], low, high, outer)]
    for j, g in enumerate(bits[1:], 1):
        a, c = state[2*j:2*j+2]
        moves = [(path+(h, carry), q) for path, total in moves
                 for x, y in splits(g, total, outer)
                 for q, h, carry in feed(g, a, c, x, y, outer)]
    return moves


def block(bits, source, lead, tail, *, outer=False, weight="pal", skip_five=False):
    """Pass a nonnegative vector through the two fixed words.

    'all' retains every bottom sum once. 'pal' restricts to even sums.
    'parent' additionally weights each digit of the bottom palindrome
    by its possible splits one step earlier.
    """
    check(weight in ("all", "pal", "parent"), "unknown weight")
    for j, (high, low) in enumerate(zip(lead, reversed(tail), strict=True)):
        first = outer and not j
        dest = Counter()
        for state, count in source.items():
            for new, q in extensions(bits, state, int(low), int(high), first):
                if weight == "all":
                    dest[new] += count
                elif q%2 == 0:
                    if first and skip_five and q == 10:
                        continue
                    factor = q//2+int(not first) if weight == "parent" else 1
                    dest[new] += count*factor
        source = dest
        if not source:
            break
    return source


def close(bits, source, body, weight):
    """Finish by forward integer arithmetic on the actual short centers."""
    size = sum(bits)
    pairs, m = divmod(len(body)-size, 2)
    check(pairs >= 1, "too short for the fixed histories")
    source = block(bits, source, body[:pairs], body[-pairs:], weight=weight)
    target = body[pairs:-pairs]
    result = 0
    for state, count in source.items():
        for d in range(10**m):
            if weight == "parent" and d%2:
                continue
            n = m
            x = str(d) if m else ""
            for i in reversed(range(len(bits))):
                a, c = state[2*i:2*i+2]
                value = int(x or "0")+int(x[::-1] or "0")+a*10**n+c
                n += bits[i]
                if not 0 <= value < 10**n:
                    break
                x = str(value).zfill(n) if n else ""
            else:
                if x == target:
                    result += count
    return result


def outer(z):
    """Exhaust all growth histories before requesting a palindrome."""
    phase = hal.phase(z)
    h, u, v, l = hal.frames()[phase]
    check(z.startswith(h+u*4) and z.endswith(v*4+l), "missing four rings")
    body = z[70:-70]
    sizes, pal = [], []
    choices = [()]
    for t in range(1, len(GROWTH)+1):
        live = []
        for bits in [prefix+(g,) for prefix in choices for g in range(2)]:
            source = Counter({(0,)*(2*t):1})
            states = block(bits, source, h, l, outer=True, weight="all")
            if states:
                live.append(bits)
                layer = block(bits, source, h, l, outer=True)
                sizes.append([len(states), len(layer)])
                if layer:
                    check(not block(bits, source, h, l, outer=True, skip_five=True),
                          "palindromic prefix starting without five")
                    pal.append(t)
        choices = live
        check(choices == [tuple(map(int, GROWTH[:t]))], "unexpected growth history")
    check(pal == {9:[6], 5:[2], 1:[]}[phase], "unexpected palindrome class")
    return dict(phase=phase, body=body, steps=pal, outer_states=sizes)


def transfer(phase, length, body, weight):
    h, u, v, l = hal.frames()[phase]
    bits = tuple(map(int, GROWTH[:length]))
    source = Counter({(0,)*(2*length):1})
    start = block(bits, source, h+u*4, v*4+l, outer=True, weight=weight)
    # Only states reachable after the outer words and at least four
    # rings are needed. Keep even the states with no path to the center.
    arcs, end = {}, {}
    todo = set(start)
    while todo:
        x = todo.pop()
        unit = Counter([x])
        arcs[x] = block(bits, unit, u, v, weight=weight)
        end[x] = close(bits, unit, body, weight)
        todo.update(v for v in arcs[x] if v not in arcs)
    keys = sorted(arcs)
    ids = {y:i for i, y in enumerate(keys)}
    # Store each row of the matrix acting on a column of counts.
    matrix = [[] for _ in keys]
    for i, y in enumerate(keys):
        for x, n in arcs[y].items():
            matrix[ids[x]].append([i, n])
    initial = [start[x] for x in keys]
    final = [end[x] for x in keys]
    samples = [initial]
    for _ in range(3):
        samples.append([sum(samples[-1][k]*a for k, a in row) for row in matrix])
    totals = [sum(x*y for x, y in zip(s, final, strict=True)) for s in samples]
    scale = 1 if weight == "pal" else 691_200
    rate = 2 if weight == "pal" else 6_320_730_931_200
    if phase == 9:
        check(len(keys) == 39 and all(d+scale*rate*a == scale*c+rate*b
                                     for a, b, c, d in zip(*samples, strict=True)),
              "third order relation")
        if weight == "pal":
            check(totals == [21, 25, 39, 47], "palindrome terms")
    else:
        check(len(keys) == 1 and matrix == [[[0, scale]]], "one-state relation")
        if weight == "pal":
            check(totals == [1]*4, "one palindrome")
    return dict(weight=weight, states=[list(y) for y in keys], matrix=matrix, initial=initial,
                final=final, terms=totals, scale=scale, rate=rate if phase == 9 else 0)


def check_examples(z, families):
    targets = []
    for _ in range(12):
        targets.append(tuple(map(int, z)))
        z = hal.pad(z)
    cases = basin.solve(targets, through=6)
    for i, case in enumerate(cases):
        k, j = divmod(i, 3)
        row = families[j]
        words = [x for _, _, pal in case.values() for x in pal]
        check(all(len(seq) in row["steps"] for seq, (_, _, pal) in case.items() if pal),
              "unexpected palindrome")
        total = 0
        for x in words:
            check(x == x[::-1] and x[0] == 5, "not a starting palindrome")
            if len(x)%2 and x[len(x)//2]%2:
                continue
            total += 5*prod(d+1 for d in x[1:len(x)//2])
        expected = [r["terms"][k] for r in row["weights"]] or [0, 0]
        check([len(words), total] == expected, "concrete reverse check")
    return len(targets)


def verify():
    z = json.loads(basin.REPORT.read_text())["merge"]["target"]
    x, families = z, []
    for j in range(3):
        row = outer(x)
        row["offset"] = j
        row["weights"] = [transfer(row["phase"], length, row["body"], weight)
                          for length in row["steps"] for weight in ("pal", "parent")]
        families.append(row)
        x = hal.pad(x)
    return dict(growth=GROWTH, classes=families, checked=check_examples(z, families))


def program(report):
    lines = ["import DecimalBranch", "", "-- Generated by scripts/decimal_branching.py.",
             "namespace DecimalBranch", "set_option maxHeartbeats 90000000",
             "set_option maxRecDepth 16384", ""]
    keys = []
    for case in report["classes"]:
        phase = case["phase"]
        for data in case["weights"]:
            key = f'{data["weight"]}{phase}'
            s, q = data["scale"], data["rate"]
            name = "family"+key

            def pairs(values):
                return "["+",".join(f"({i},{n})" for i, n in values)+"]"

            final = pairs((i, n) for i, n in enumerate(data["final"]) if n)
            matrix = "[\n    "+",\n    ".join(map(pairs, data["matrix"]))+"]"
            lines.extend([f"def mat{key} : List Row := {matrix}",
                          f"def src{key} : Vector := {data['initial']}",
                          f"def dst{key} : Row := {final}",
                          f"def {key} := count mat{key} src{key} dst{key}", ""])
            if phase == 5:
                a, = data["initial"]
                b, = data["final"]
                lines += [f"theorem {name} (k : Nat) :",
                          f"    {key} k = {a*b}*{s}^k := single {s} {a} {b} k"]
            else:
                lines += [f"theorem {name} (k : Nat) :",
                          f"    {key} (k+3) + {s*q}*{key} k =",
                          f"    {s}*{key} (k+2) + {q}*{key} (k+1) :=",
                          f"  recurrence (s:={s}) (q:={q}) (m:=mat{key}) (v:=src{key})",
                          f"    (by decide +kernel) dst{key} k"]
            keys.append("DecimalBranch."+name)
            lines.extend(["", "#print axioms "+name, ""])
    lines.extend(["theorem palindromes (n : Nat) :",
                  "    pal9 (2*n) = 18*2^n+3 ∧ pal9 (2*n+1) = 22*2^n+3 := by",
                  "  apply formula (by decide +kernel) (by decide +kernel) (by decide +kernel)",
                  "  intro j", "  simpa only [Nat.one_mul] using familypal9 j",
                  "", "#print axioms palindromes", "", "end DecimalBranch", ""])
    keys += ["DecimalBranch."+n for n in ("palindromes", "recurrence", "formula", "single")]
    return "\n".join(lines), keys


def proof(report, write):
    src, keys = program(report)
    modules = ("DecimalBranch", "DecimalBranchCounts")
    path = ROOT/"formal/DecimalBranchCounts.lean"
    if write:
        path.write_text(src)
    check(path.read_text() == src, "generated matrix proof")
    with TemporaryDirectory() as tmp:
        info = proof_replay.verify(Path(tmp), modules, keys)
    info["inputs"] = {m: proof_replay.replay.digest(ROOT/"formal"/(m+".lean")) for m in modules}
    store(ROOT/"results/decimal_branching_lean.json", info, write)
    print("Replayed", info["declarations_checked"], "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    data = verify()
    store(REPORT, data, args.write)
    if args.lean:
        proof(data, args.write)


if __name__ == "__main__":
    main()
