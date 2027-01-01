"""Reuse the even nine-step graph with an arbitrary middle at time nine.

The integer count for the first nine additions is unconditional. A later
horizon needs a separate guard that covers the prescribed outer sums
starting at time nine.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from functools import lru_cache
import lzma
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_nine as m  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_nine_open.json"
PROOF = ROOT/"results/decimal_nine_open_lean.json"
MODULES = m.MODULES+tuple("""
    PellSlot NineOpen NineOpenRate NineForce NineFree NineSingle NineWindow NineAccess
""".split())


@lru_cache(maxsize=10000)
def robust(x, q, z, steps=9):
    """Check two pairs by decimal place values. Each new inward carry
    may be chosen independently, including choices no actual input uses."""
    if not steps:
        return True
    a, b, held = next(m.fields(x))
    lo = str((10*z+q+a) % 100).zfill(2)[::-1]
    for c in (0, 1):
        high = 10*q+z+c-100*b
        if not 0 <= high < 100:
            return False
        hi = str(high).zfill(2)
        if held >= 0:
            hi = str(held)+hi[0]
        if not robust(x//64, *(int(l)+int(r) for l, r in zip(lo, hi)), steps=steps-1):
            return False
    return True


def collar(node):
    for q in (8, 10):
        for x in node.modes:
            if robust(x, q, 7) and robust(x, q, 8):
                return x, q
    raise ValueError("missing robust collar")


def tip(nodes, source, q, digit):
    """Choose a literal centre and an outer pair giving zero output ends."""
    for p, k in source.edges:
        if p != q:
            continue
        for y in nodes[k].modes:
            try:
                rows = m.literal(1, y, digit, zero=False)
            except ValueError:
                continue
            for x in source.modes:
                if m.edge(x, y, q):
                    return x, y, q, digit, rows
    return None


def tips(nodes, source):
    for q, digit in ((2, 2), (8, 4)):
        left = tip(nodes, source, q, digit)
        right = tip(nodes, source, q+9, digit)
        if left and right:
            check(m.weight(q)+m.weight(q+9) == 11, "wrong count at level one")
            return left, right
    raise ValueError("missing literal tips")


def openings(nodes):
    base, first = m.inspect(0, nodes)[:2]
    free, one = {}, {}
    for i, (a, b) in enumerate(zip(base, first)):
        if a == 1 and b == 0:
            free[i] = collar(nodes[i])
        elif a == 0 and b == 11:
            one[i] = tips(nodes, nodes[i])
        else:
            check(a == b == 0, "unexpected entry")
    return free, one


def factor(r):
    check(r >= 0, "negative excess")
    if r < 2:
        return 1
    if r < 4:
        return 17
    return 153*10**(r-4)


def exponent(depth):
    check(depth >= 29, "need at least 29 pairs")
    return 123*(2*depth)//200-8


def example(nodes, free, one, pairs, middle):
    """Return one actual input of width 2*(pairs+8)+len(middle).
    With at least four extra digits, fix two pairs and keep all interior digits.
    """
    check(pairs >= 21, "not enough pairs")
    check(not middle or (middle.isascii() and middle.isdigit()), "invalid word")
    if len(middle) in (2, 3):
        return example(nodes, free, one, pairs+1, middle[2:])
    short = len(middle) == 1
    allowed = one if short else free
    levels = [[int(i in allowed) for i in range(len(nodes))]]
    for _ in range(pairs-int(short)):
        levels.append(m.multiply(nodes, levels[-1]))
    index = 0
    sums = list(m.OUTER[0])
    for level in reversed(levels[:-1]):
        q, index = next((q, j) for q, j in nodes[index].edges if level[j])
        sums.append(q)
    if short:
        x, y, q, digit, rows = one[index][int(middle) % 2]
        sums.append(q)
        middle = str(digit)
    elif middle:
        sums.extend((free[index][1], 7+int(middle[1]) % 2))
        middle = middle[2:-2]
    return ("".join(str(min(9, q)) for q in sums)+middle+
            "".join(str(max(0, q-9)) for q in reversed(sums)))


def validate(start, depth):
    x = int(start)
    check(str(x) == start, "leading zero")
    for _ in range(9):
        check(str(x) != str(x)[::-1], "early palindrome")
        x += int(str(x)[::-1])
    word = str(x)
    zeros = "0"*(depth-8)
    check(len(word) == len(start)+5 and word.startswith("10755470"+zeros)
          and word.endswith(zeros+"10755470"), "bad ends")
    return word


def summary(raw, nodes):
    free, one = openings(nodes)
    examples = []
    for v in ("", "3", "73", "730", "7354", "9999999999", "00123456789100"):
        start = example(nodes, free, one, 21, v)
        check(len(start) == 58+len(v), "wrong length")
        examples.append(dict(start=start, ninth=validate(start, 29)))
    return dict(graph_sha256=sha256(raw).hexdigest(),
                collars=[[j, u, q] for j, (u, q) in free.items()],
                tips=[[j, *[list(s[:4]) for s in group]] for j, group in one.items()],
                factor_0_to_6=[factor(r) for r in range(7)],
                depth=16666670, exponent=exponent(16666670), examples=examples)


def as_tip(data):
    x, y, q, d, rows = data
    return f"⟨{x},{y},{q},{d},{rows}⟩".replace(", ", ",")


def programs(nodes, size=160):
    """Independent centre obligations, attached to already checked graph rows."""
    free, one = openings(nodes)
    pre = ["namespace Nine.Open", "open Nine.NineEven",
           "set_option maxHeartbeats 30000000", "set_option maxRecDepth 8192"]
    parent = "NineEven"
    header = ["import NineAccess"]
    count = 0
    for j, a in enumerate(range(0, len(nodes), size)):
        lines = [f"import {parent}"]+header+pre
        proofs = []
        for i in range(a, min(a+size, len(nodes))):
            if i in free:
                u, q = free[i]
                term = f"two_case n{i} {u} {q} (by decide +kernel) (by decide +kernel)"
            elif i in one:
                s, t = one[i]
                term = (f"one_case n{i} {as_tip(s)} {as_tip(t)} "
                        "(by decide +kernel) (by decide +kernel)")
            else:
                term = f"nil_case n{i} (by decide +kernel)"
            proofs.append(f"({term})")
        lines.append(f"theorem fit{j} : g{j} access :=\n  "+m.bundle(proofs, ","))
        lines.extend(["end Nine.Open", ""])
        name = f"NineAccessPart{j}"
        yield name, "\n".join(lines)
        parent = name
        header = []
        count += 1
    body = m.bundle([f"fit{j}" for j in range(count)], ",")
    yield "NineExtension", (f"import {parent}\n"+"\n".join(pre)+"\n"
                            f"theorem allFit : allNodes access :=\n  {body}\n"+FINISH)


FINISH = """
open PellMiddle (tally)

private theorem from_inside (x : Node) (m : inside x) : access x := m _ allFit

theorem many (r n : Nat) :
    factor r*10^exponent n ≤ tally (58+2*n+r) (reaches (21+n)) :=
  result (R:=inside) (fun _ h => h _ closed) from_inside m0 (by decide +kernel) root r n

theorem all_widths (r n : Nat) :
    10^(exponent n+(r-2)) ≤ tally (58+2*n+r) (reaches (21+n)) := by
  rw [Nat.pow_add,Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (simple r)) (many r n)

theorem continuation (r n t : Nat) (s : safe (21+n) t) :
    factor r*10^exponent n ≤ tally (58+2*n+r) (PellLengths.avoids (9+t)) := by
  apply Nat.le_trans (many r n)
  exact PellLengths.mono (fun _ _ a => inherits a s)

theorem long (r : Nat) (h : safe 16666662 100733734) :
    factor r*10^20499996 ≤ tally (33333340+r) (PellLengths.avoids 100733743) := by
  have c := continuation r 16666641 100733734 h
  rw [show exponent 16666641=20499996 by decide +kernel] at c
  exact c

end Nine.Open
"""

KEYS = """
    Nine.Open.all_widths Nine.Open.many Nine.Open.continuation Nine.Open.long
    Nine.Open.weighted Nine.Open.transfer Nine.Open.forced Nine.Open.free
    Nine.Open.tips Nine.Open.frame_count Nine.Open.inherits
""".split()


def proof(folder, raw, nodes, write):
    from scripts import proof_replay as pr
    kernel = pr.replay.Kernels(folder)
    sources, generated = {}, {}
    for name in MODULES:
        path = ROOT/"formal"/(name+".lean")
        (folder/path.name).write_bytes(path.read_bytes())
        kernel.compile(name)
        sources["formal/"+path.name] = pr.replay.digest(path)
    for gen in (m.programs(0, nodes), programs(nodes)):
        for name, src in gen:
            path = folder/(name+".lean")
            path.write_text(src)
            generated[path.name] = pr.replay.digest(path)
            print("Compiling", name, flush=True)
            kernel.compile(name)
    data = pr.verify_export(kernel, "NineExtension", KEYS)
    data.update(inputs=sources, programs=generated, graph_sha256=sha256(raw).hexdigest())
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    raw = lzma.decompress(m.ARCHIVE.read_bytes())
    nodes = m.parse(raw)[0]
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof(Path(tmp), raw, nodes, args.write)
        return
    data = summary(raw, nodes)
    store(REPORT, data, args.write)
    print(data["depth"], data["exponent"], data["factor_0_to_6"])


if __name__ == "__main__":
    main()
