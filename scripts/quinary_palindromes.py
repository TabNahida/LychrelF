"""Base-five palindromic seeds and an integer lower bound for their count."""
from __future__ import annotations

import argparse
from functools import cache
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import quinary as q  # noqa: E402
from scripts.return_seeds import check, step, store, value  # noqa: E402

DIGITS = ROOT / "results/quinary_palindromes.txt"
REPORT = ROOT / "results/quinary_palindromes.json"
LINES = (1, 2, 5)


@cache
def example(line):
    """One palindrome, its insertion position, and the targeted 22-phase family."""
    s = DIGITS.read_text().splitlines()
    check(len(s) == len(LINES), "number of palindromes")
    raw = s[LINES.index(line)]
    check(raw and raw[0] != "0" and set(raw) <= set("01234") and raw == raw[::-1], "palindrome")
    job, ref = list(q.inputs())[line-1]
    return tuple(map(int, raw)), job[4], q.paired.phases(job, ref)


def numeral(word):
    return "".join(map(str, word))


def boundary(w, z, cut):
    grow = len(z)-len(w)
    check(grow in (0, 1), "bad growth")
    a = value(5, w[:cut])+value(5, w[:-cut-1:-1])-5**grow*value(5, z[:cut])
    c, rem = divmod(value(5, w[-cut:])+value(5, w[cut-1::-1])-value(5, z[-cut:]), 5**cut)
    check(-1 <= a < 5**grow and c in (0, 1) and not rem, "inconsistent carry")
    return (4+2*(a+1) if grow else -2*a)+c


def trace(line, middle=None):
    """Check independent ordinary integer additions and extract the two boundary carries."""
    seed, cut, phases = example(line)
    if middle is not None:
        h = len(seed)//2
        check(len(seed) % 2 == 1 and 0 <= middle < 5, "middle digit")
        seed = seed[:h]+(middle,)+seed[h+1:]
    words = [seed]
    bits = ""
    key = 0
    for t in range(14):
        w = words[-1]
        check((w == w[::-1]) == (t == 0), "palindrome at the wrong time")
        z = step(5, w)
        check(value(5, w)+value(5, w[::-1]) == value(5, z), "integer addition")
        check(t == 0 or w[:cut] != w[-cut:][::-1], "missing outer mismatch")
        words.append(z)
        if t == 13:
            break
        bits += str(len(z)-len(w))
        key |= boundary(w, z, cut) << (4*t)
    check(words[-1] == phases[9][0], "wrong phase 9")
    ref = phases[8][0]
    check(all(x+y == l+r for x, y, l, r in
              zip(words[13], reversed(words[13]), ref, reversed(ref), strict=True)), "phase 8 sums")
    return words, bits, key


def insert(seed, cut, block):
    w = tuple(map(int, block))
    return seed[:cut]+w+seed[cut:-cut]+w[::-1]+seed[-cut:]


def check_loop(line, block):
    seed, cut, phases = example(line)
    w, p = insert(seed, cut, block), cut+len(block)
    for t in range(14):
        check((w == w[::-1]) == (t == 0), "extra visit")
        check(w[:cut]+w[p:-p]+w[-cut:] == seed, "insertion changed the outside or centre")
        z = step(5, w)
        if t < 13:
            check(boundary(w, z, cut) == boundary(w, z, p), "walk is not closed")
        else:
            check(all(w[j]+w[-1-j] == 4 for j in range(cut, p)), "terminal sum")
        w, seed = z, step(5, seed)
    ref, a = phases[9]
    check(w == q.paired.insert(ref, cut, a, 5, len(block)), "loop arrival")


def report():
    rows = []
    for line, size, block in zip(LINES, (1619, 1706, 2542),
                                 ("14034130", "14034130", "04211301"), strict=True):
        words, bits, key = trace(line)
        check(len(words[0]) == size, "palindrome width")
        for k in (1, 2, 7):
            check_loop(line, block*k)
        rows.append(dict(seed_line=line, digits=size, growth=bits, cut=example(line)[1],
                         root=key, loop=block, step=14, target_phase=9))
    check(rows[0]["root"] == rows[1]["root"] and rows[0]["growth"] == rows[1]["growth"],
          "different roots")
    trace(1, middle=1)
    return dict(base=5, digit_lines_sha256=sha256(DIGITS.read_bytes()).hexdigest(),
                examples=rows, alternative_center=1)


def verify_graph(path, root, bits):
    """Read the labelled graph, rederive every sum, and replay A^76 and A^77 exactly."""
    with path.open() as f:
        n = int(f.readline())
        keys, edges = [], []
        for _ in range(n):
            k, *arcs = map(int, f.readline().split())
            keys.append(k)
            check(len(arcs) == len(set(arcs)) > 0, "empty row or repeated arc")
            edges.append(arcs)
        count = tuple(map(int, f.readline().split()))
        check(not f.read(), "trailing graph data")
    check(keys[0] == root and len(set(keys)) == n and all(0 <= k < 16**13 for k in keys),
          "vertex identifiers")
    # For known start and end cuts, both new digits follow directly
    # from ordinary arithmetic. No backwards masks or lookahead here.
    states = [tuple((k >> (4*i)) & 15 for i in range(13)) for k in keys]
    grow = tuple(map(int, bits))
    a = tuple((k-4)//2-1 if k >= 4 else -(k//2) for k in range(16))
    incoming = [[] for _ in range(n)]
    for i, (codes, row) in enumerate(zip(states, edges, strict=True)):
        check(all((c >= 4) == g for c, g in zip(codes, grow, strict=True)), "growth changed")
        for e in row:
            j, d = divmod(e, 8)
            check(0 <= j < n and d < 5, "edge")
            u = 2*d
            for c, r, g in zip(codes, states[j], grow, strict=True):
                high, rem = divmod(u+5*a[c]-a[r], 5 if g else 1)
                low = u+(c & 1)-5*(r & 1)
                if rem or not (0 <= high < 5 and 0 <= low < 5):
                    raise ValueError("invalid digit transition")
                u = high+low
            check(u == 4, "terminal pair sum")
            incoming[j].append(i)
    x = [1]+[0]*(n-1)
    history = [1]
    for _ in range(76):
        x = [sum(x[i] for i in col) for col in incoming]
        history.append(x[0])
    y = [sum(x[i] for i in col) for col in incoming]
    check(count == (x[0], y[0]) and min(x) > 0, "root count or support")
    check(all(1000*v >= 2543*u for u, v in zip(x, y, strict=True)), "growth bound")
    check(all(history[12:]), "gap after length 12")
    return dict(vertices=n, edges=sum(map(len, edges)), factor=[2543, 1000],
                power=76, counts=history+[y[0]], threshold=1706+2*12-1)


SOURCE = ROOT / "formal/QuinaryPalindromes.lean"
GRAPH = ROOT / "results/quinary_palindrome_graph.json"
LEAN = ROOT / "results/quinary_palindromes_lean.json"
CASES = (("odd", 1, None), ("alternate", 1, 1), ("even", 2, None), ("long", 5, None))


def source():
    out = ["""import PalEntrance
import Quinary

/-! Generated by scripts/quinary_palindromes.py. Indices into the eight
base-five families start at zero. Every trajectory joins phase 9. -/
namespace QuinaryPalindromes
open Ordinary Coded PalEntrance
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 262144

def target (i : Fin 8) :=
  let row := Quinary.row i
  (phase row.first row.rest 9).num 5 0

theorem safe (i : Fin 8) : Lychrel Quinary.hb (target i) := by
  have wide : ∀ j : Fin 8, 9 ≤ (Quinary.row j).rest.length := by decide +kernel
  exact phase_safe Quinary.hb (Quinary.chain_ok i) 0 9 (wide i)
"""]
    for name, line, middle in CASES:
        rows = trace(line, middle)[0]
        start = q.paired.ct.literal(value(5, rows[0]))
        w = len(rows[0])
        sizes = ",".join(str(len(u)) for u in rows[1:14])
        i = line-1
        out.append(f"""def {name}Seed : Nat := {start}

theorem {name} :
    width 5 {name}Seed = {w} ∧ {name}Seed = rev 5 {name}Seed ∧
    orbit 5 {name}Seed 14 = target {i} ∧
    VanLandingham.Lychrel 5 {name}Seed ∧ ¬Lychrel Quinary.hb {name}Seed :=
  arrival Quinary.hb (d:={w.bit_length()}) (ws:=[{sizes}])
    (by decide +kernel) (safe {i})
""")
    out.extend("#print axioms QuinaryPalindromes."+name for name, _, _ in CASES)
    return "\n".join(out)+"\nend QuinaryPalindromes\n"


def search(bin_dir, data):
    program = bin_dir/"quinary_palindromes"
    inputs = "".join(numeral(example(i)[2][8][0])+"\n" for i in LINES)
    output = subprocess.check_output([program, "seeds"], input=inputs, text=True)
    check(output == DIGITS.read_text(), "palindrome search changed")
    e = data["examples"][0]
    with TemporaryDirectory() as td:
        graph = Path(td)/"graph.txt"
        with graph.open("w") as f:
            subprocess.run([program, "graph", str(e["root"])], stdout=f, check=True)
        return verify_graph(graph, e["root"], e["growth"])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--keep", type=Path)
    args = ap.parse_args()
    data = report()
    store(REPORT, data, args.write)
    text = source()
    if args.write:
        SOURCE.write_text(text)
    check(SOURCE.read_text() == text, "palindrome proof table changed")
    print("Verified four palindromes reaching phase 9 of their respective families", flush=True)
    if args.search:
        counts = search(args.bin_dir, data)
        store(GRAPH, counts, args.write)
        print("Replayed", counts["edges"], "edges and the 2543/1000 inequality", flush=True)
    if args.lean:
        from scripts import proof_replay
        modules = (*q.paired.replay.MODULES, "RunInvariant", "RunMarker", "Quinary", "PowerBases",
                   "PowerAncestors", "PowerCount", "EvenEntrance", "PositiveSteps",
                   "PalEntrance", "QuinaryPalindromes")
        keys = ["QuinaryPalindromes."+name for name, _, _ in CASES]+[
            "PalEntrance.arrival", "PalEntrance.phase_safe", "QuinaryPalindromes.safe"]
        with TemporaryDirectory() as folder:
            record = proof_replay.verify(args.keep or Path(folder), modules, keys)
        store(LEAN, record, args.write)
        print("Checked", record["declarations_checked"], "declarations in both kernels")


if __name__ == "__main__":
    main()
