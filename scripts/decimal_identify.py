"""Read the growth phase of a deep decimal return at any spacing through 53.

Replay the two CUDA directions with --search. The default checks the
census, the phase computation and the sharpness examples with Python.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_exterior as ext, decimal_phase as phase, end_witness  # noqa: E402
from scripts.return_seeds import check, step, store  # noqa: E402
from scripts.seven_exterior import native  # noqa: E402

DATA = ROOT/"results/decimal_identify.txt"
SEEDS = ROOT/"results/decimal_identify_seeds.txt"
REPORT = ROOT/"results/decimal_identify.json"
LEAN = ROOT/"formal/DecimalIdentify.lean"
PROOF = ROOT/"results/decimal_identify_lean.json"
A = "00001010100101010010100010001010100100111000011100011"
B = "00010101001010101010101010101001001010101001010100101"
S34 = "0001010101001001010101001010100101"
S42 = "001001010101001010101"
DEPTH = 2655
SKIP = {34: (S34,), 42: (S42,), 53: (A, B)}
# Labels use the shortest binary period. The 42-step check still needs
# all 42 positions. A shorter binary period need not shorten the sums.
SPECIAL = ((17, A, 53, 8), (70, B, 53, 8), (123, S34, 34, 9), (157, S42, 42, 25))
PATTERNS = (*phase.PATTERNS, A, B, S34, S42)
TURN = list(phase.TURN)
for base, word, _, _ in SPECIAL:
    TURN.extend(base+(j+1) % len(word) for j in range(len(word)))


def rotation(s, i):
    return s[i:]+s[:i]


def census(data):
    """Check every root by growth count and exhaust the last retained layer."""
    it = iter(data.splitlines())
    result = []
    check({p for p, d in ext.MAXIMUM.items() if d >= DEPTH} == {34, 42}, "short spacings")
    for p, words in SKIP.items():
        roots = ext.necklaces(p)
        counts = {}
        widths = []
        for line in it:
            if line.startswith("D "):
                break
            tag, i, n = line.split()
            j, m = int(i), int(n)
            check(m > 0, "positive layer size")
            if tag == "R":
                check(j not in counts, "duplicate root count")
                counts[j] = m
            else:
                check(tag == "L" and j == len(widths)+1, "layer sequence")
                widths.append(m)
        else:
            raise ValueError("missing result")
        total, work, h = sum(roots.values()), sum(widths), len(widths)
        check(counts == roots and widths[0] == total-len(words), "outer census")
        for bits in words:
            check(p % len(bits) == 0 and ext.excluded_count(p, bits) == 1, "omitted root")
        check(line == f"D {p} {total} {len(words)} {h} {work} 0" and h+2 <= DEPTH,
              "incomplete exhaustion")
        result.append(dict(steps=p, omitted=words, roots=total, visits=work, last=h,
                           last_size=widths[-1], upper=h+1))
    check(next(it, None) is None, "trailing data")
    return result


def replay(folder, capacity, cache):
    records = []
    for p, words in SKIP.items():
        trials = []
        for direction in range(2):
            print("CUDA", p, direction, flush=True)
            args = (str(p), str(DEPTH-1), str(direction), str(capacity), *words)
            trials.append(native(folder/"cuda_exterior", args, "", cache))
        check(trials[0] == trials[1], "opposite directions disagree")
        records.append(trials[0])
    return "".join(records)


def short_patterns():
    """Keep every closed walk, without fixing the number of turns."""
    nodes, counts = [(i,) for i in range(17)], []
    for k in range(1, 5):
        graph = phase.graph(nodes, k)
        active, rounds = set(graph), 0
        while True:
            targets = {v for u in active for v in graph[u]}
            keep = {u for u in active & targets if graph[u] & active}
            if keep == active:
                break
            active, rounds = keep, rounds+1
        nodes = sorted(active)
        counts.append(dict(width=k, size=len(graph), rounds=rounds, kept=len(nodes)))
    return nodes, counts


def first(bits):
    """Walk the first-sum graph with the prescribed time origin."""
    paths = [(v,) for v in range(1, 19)]
    for bit in bits:
        nxt = []
        for path in paths:
            v = path[-1]
            if bit == "1" and v >= 9:
                nxt.append((*path, v % 10+1))
            elif bit == "0" and v <= 9:
                nxt.append((*path, 2*v))
                if v < 9:
                    nxt.append((*path, 2*v+1))
        paths = nxt
    q, = (t for t in paths if t[0] == t[-1])
    cut = bytes(4+2*(u-9)+(u >= 10) if b == "1" else 2*(v-2*u)
                for b, u, v in zip(bits, q, q[1:]))
    return cut, bytes(q[:-1])


def outgoing():
    table = [[[] for _ in range(19)] for _ in range(26)]
    for i in range(26):
        for r, steps in enumerate(ext.incoming(i, ext.SUMS)):
            for q, letter in steps:
                table[i][q].append((r, letter))
    return table


OUT = outgoing()


def children(row, record):
    """Enumerate a closed row forward and require an open walk below it."""
    n = len(row)
    symbols, values = bytearray(n), bytearray(n)
    starts = ext.possible(row) & ext.SUMS
    allowed = [0]*(n+1)

    def extend(i, v, mask):
        if i == n:
            yield bytes(symbols), bytes(values) if record else None
            return
        values[i] = v
        for r, u in OUT[row[i]][v]:
            if (allowed[i+1] >> r) & 1:
                m = ext.forward(u, mask)
                if m:
                    symbols[i] = u
                    yield from extend(i+1, r, m)

    while starts:
        bit = starts & -starts
        starts -= bit
        allowed[n] = bit
        for j in reversed(range(n)):
            allowed[j] = ext.pre(row[j], allowed[j+1]) & ext.SUMS
            if not allowed[j]:
                break
        else:
            if allowed[0] & bit:
                yield from extend(0, bit.bit_length()-1, ext.SUMS)


def projected(bits, depth, folder):
    """After four rows retain only distinct histories of the four sums."""
    root, start = first(bits)
    counts = [0]*depth
    profiles = set()

    def expand(row, k, history):
        counts[k-1] += 1
        if k == depth:
            profiles.add(history)
            return
        for nxt, sums in children(row, k < 4):
            expand(nxt, k+1, history+(sums,) if k < 4 else history)

    expand(root, 1, (start,))
    nodes = sorted({(j, *q) for path in profiles for j, q in enumerate(zip(*path, strict=True))})
    check(nodes and len(counts) == depth, "empty classification")
    if folder:
        rows = native(folder/"decimal_identify", (bits, str(depth)), "", None).splitlines()
        check(rows[0] == "D "+" ".join(map(str, counts)), "reverse layer sizes")
        check([tuple(map(int, s.split())) for s in rows[1:]] == nodes, "reverse projections")
    return nodes, counts


def classify(folder=None):
    nodes, old = short_patterns()
    more = []
    for i, word, p, d in SPECIAL:
        rows, counts = projected(word*(p//len(word)), d, folder)
        candidates = sorted({(i+j % len(word), *q) for j, *q in rows})
        print("phases", i, p, counts[-1], len(candidates), flush=True)
        nodes.extend(candidates)
        more.append(dict(base=i, steps=p, word=word, counts=counts, candidates=len(candidates)))
    table = {tuple(q): i for i, *q in nodes}
    check(len(nodes) == len(table) and set(table.values()) == set(range(178)), "phase collision")
    check(all(len({q[0] for q, j in table.items() if j == i}) == 1 for i in range(178)),
          "first sum")
    return dict(short_patterns=phase.PATTERNS, pruning=old, special=more, entries=nodes), table


def observations(table):
    """If labels differ, how many observations can still agree?"""
    result = []
    for k in range(1, 5):
        groups = defaultdict(set)
        for q, i in table.items():
            groups[q[:k]].add(i)
        active = {tuple(sorted(pair)) for s in groups.values() for pair in combinations(s, 2)}
        counts = [len(active)]
        while active:
            active = {(i, j) for i, j in active if tuple(sorted((TURN[i], TURN[j]))) in active}
            check(len(active) < counts[-1], "indistinguishable phases")
            counts.append(len(active))
        result.append(dict(pairs=k, prefixes=len(groups), possible_collisions=counts,
                           sufficient=len(counts)))
    return result


def sums(x):
    return tuple(int(a)+int(b) for a, b in zip(x[:4], x[::-1]))


def orbit(seed, steps):
    check(seed.isascii() and seed.isdigit() and seed[0] != "0", "digits")
    x, bits = seed, ""
    path = [x]
    for _ in range(steps):
        y = "".join(map(str, step(10, tuple(map(int, x)))))
        bits += str(len(y)-len(x))
        path.append(y)
        x = y
    return path, bits


def agreement(x, y):
    return next((i for i in range(len(x)) if x[i] != y[i] or x[~i] != y[~i]), len(x))


def examples():
    """Compute the 53-step examples by columns, then again with big integers."""
    a, b, c = SEEDS.read_text().splitlines()
    records = []
    for x, tag in zip((a, b, c), "ABC"):
        path, bits = orbit(x, 53)
        y = path[-1]
        d = agreement(x, y)
        diff = x[d]+x[~d]+y[d]+y[~d]
        witness = end_witness.Witness(10, d, len(x), bits, diff, "DecimalIdentify."+tag,
                                      "orbit", "decimal_identify", SEEDS, PROOF)
        check(witness.record(x)[0] == y, "integer orbit")
        p = (bits in A+A, bits in B+B)
        check(p == (tag == "A", tag == "B"), "growth pattern")
        check(d >= DEPTH if tag != "C" else d == DEPTH-1, "example depth")
        records.append((x, y, witness))
    return records


def lower_bounds(table, records, sizes, fixed):
    """Compare actual observations at distinct phases, allowing shifted starts."""
    a, b = [v[0] for v in records[:2]]
    c = (ROOT/"results/decimal_21144.txt").read_text().strip()
    e, = (r.split()[1] for r in ext.SEEDS.read_text().splitlines() if r.startswith("42 "))
    paths = {}
    windows = {}
    growth = "".join(PATTERNS)
    for tag, seed, p, offsets in (("A", a, 53, (0, 1, 49)), ("B", b, 53, (0, 1, 35, 49)),
                                  ("34", c, 34, (20,)), ("42", e, 42, (10,))):
        seq, bits = orbit(seed, p+max(offsets))
        for t in offsets:
            u, v = seq[t], seq[t+p]
            d = agreement(u, v)
            check(d >= DEPTH, "shifted match")
            labels = [table[sums(z)] for z in seq[t:t+p+1]]
            check(labels[0] == labels[-1] and labels[1:] == [TURN[i] for i in labels[:-1]],
                  "observed phase sequence")
            check(bits[t:t+p] == "".join(growth[i] for i in labels[:-1]), "observed gain")
            paths[tag, t] = seq[t:t+p+1]
            windows[tag, t] = dict(source=tag, offset=t, phase=labels[0], depth=d)
    def compare(k, left, right, length):
        check(windows[left]["phase"] != windows[right]["phase"], "same phase")
        check(length <= min(len(paths[left]), len(paths[right])), "short example")
        check(all(sums(u)[:k] == sums(v)[:k] for u, v in
                  zip(paths[left][:length], paths[right][:length])), "unmatched observations")
        return dict(pairs=k, length=length, left=windows[left], right=windows[right])

    mixed = [(("B", 35), ("34", 20)), (("B", 35), ("42", 10)), (("A", 0), ("B", 0))]
    cases = [compare(k, u, v, sizes[k-1]-1) for k, (u, v) in enumerate(mixed, 1)]
    exact = [compare(k, ("A", t), ("B", t), fixed[k-1]-1) for k, t in enumerate((49, 0, 0), 1)]
    x, y = paths["A", 1][0], paths["B", 1][0]
    check(x[:3] == y[:3] == "707" and x[-3:] == y[-3:] == "806", "three literal pairs")
    check(sums(x) != sums(y) and windows["A", 1]["phase"] != windows["B", 1]["phase"],
          "fourth observation")
    literal = [dict(**windows[z, 1], sums=sums(paths[z, 1][0])) for z in ("A", "B")]
    return dict(collisions=cases, at_53=exact, literal=literal)


def source(records):
    code = "import ExteriorOrbit\nimport HexLiteral\n\n"
    keys = []
    for seed, last, w in records:
        code += w.source(seed).split("\n\n", 1)[1]+"\n"
        depth = (len(last)-1).bit_length()
        code += f"""namespace {w.module}
set_option maxHeartbeats 0
set_option maxRecDepth {2**(depth+1)}
set_option exponentiation.threshold {2**(depth+1)}

theorem nonpalindrome : ∀ i, i ≤ 53 →
    Ordinary.orbit 10 first i ≠ Ordinary.rev 10 (Ordinary.orbit 10 first i) := by
  intro i h
  have len : (widths ++ [{len(last)}]).length = 53+1 := by decide +kernel
  exact ExteriorOrbit.verify (by decide : 1 < 10) (x:=first)
    (d:={depth}) (ns:=widths ++ [{len(last)}]) (by decide +kernel)
    i (by rw [len]; exact Nat.lt_succ_of_le h)

#print axioms nonpalindrome
end {w.module}

"""
        keys.extend([*w.names, w.module+".nonpalindrome"])
    return code.rstrip()+"\n", keys


def prove(records, keys, write):
    from scripts import proof_replay
    modules = (*proof_replay.replay.MODULES, "EndAgreement", "ImagePairs", "ExteriorOrbit", LEAN.stem)
    with TemporaryDirectory() as tmp:
        data = proof_replay.verify(Path(tmp), modules, keys)
    text = "\n".join(data.pop("statements"))
    for seed, _, w in records:
        statement = text.split("theorem "+w.names[1], 1)[1].split("theorem ", 1)[0]
        match = re.search(rf"EndAgreement\.Agree _\s+\(OfNat\.ofNat {w.width}\)\s+(\d+)", statement)
        check(match and match[1] == seed, "exported example")
    files = [ROOT/"formal"/(name+".lean") for name in modules]+[SEEDS]
    data["inputs"] = {str(f.relative_to(ROOT)): proof_replay.replay.digest(f) for f in files}
    data["theorems"] = keys
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true", help="repeat both CUDA directions")
    ap.add_argument("--native", action="store_true", help="check the projections backwards in C++")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--capacity", type=int, default=7340032)
    args = ap.parse_args()
    data = replay(args.bin_dir, args.capacity, args.cache) if args.search else DATA.read_text()
    scans = census(data)
    stats, table = classify(args.bin_dir if args.native or args.search else None)
    observed = observations(table)
    sizes = [r["sufficient"] for r in observed]
    check(sizes == [36, 20, 4, 1], "observation counts")
    at_53 = observations({q: i for q, i in table.items() if 17 <= i < 123})
    fixed = [r["sufficient"] for r in at_53]
    check(fixed == [18, 9, 4, 1], "53-step observations")
    records = examples()
    proof, keys = source(records)
    lower = lower_bounds(table, records, sizes, fixed)
    starts = [dict(width=w.length, depth=w.width, schedule=w.pattern, next_pair=w.first_difference)
              for _, _, w in records]
    report = dict(depth=DEPTH, data_sha256=sha256(data.encode()).hexdigest(),
                  seeds_sha256=sha256(SEEDS.read_bytes()).hexdigest(), scans=scans, starts=starts,
                  observations=observed, at_53=at_53, examples=lower, **stats)
    if args.write and args.search:
        DATA.write_text(data)
    check(DATA.read_text() == data, "CUDA records changed")
    if args.write and (not LEAN.exists() or LEAN.read_text() != proof):
        LEAN.write_text(proof)
    check(LEAN.read_text() == proof, "example proof source")
    store(REPORT, report, args.write)
    print(len(table), "entries,", len(TURN), "phases,", sizes)
    if args.lean:
        prove(records, keys, args.write)


if __name__ == "__main__":
    main()
