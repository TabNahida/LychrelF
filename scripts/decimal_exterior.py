"""Sharp decimal end agreements at all spacings through 52.

The optional GPU replay searches in both directions. By default check
the orbit arithmetic, root census and last layer of each saved frontier,
including arbitrary-width centers, using only the standard library.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from math import gcd
import re
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402
from scripts import decimal_depth, end_witness  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.seven_exterior import native  # noqa: E402

DATA = ROOT/"results/decimal_exterior.txt"
SEEDS = ROOT/"results/decimal_exterior_seeds.txt"
REPORT = ROOT/"results/decimal_exterior.json"
LEAN = ROOT/"formal/DecimalExterior.lean"
MAXIMUM = dict(enumerate((
    2, 2, 5, 4, 2, 8, 12, 16, 5, 44,
    23, 8, 54, 16, 42, 21, 56, 30, 47, 111,
    54, 65, 42, 62, 29, 254, 111, 434, 173, 61,
    294, 121, 21144, 176, 493, 250, 165, 148, 227, 118,
    2785, 128, 1158, 357, 819, 761, 412, 260, 552, 1300,
    1742,
), 2))
PATTERNS = ('01010101', '00001110001', '000100010001')
OMIT = {p: tuple(s for s in PATTERNS if p % len(s) == 0) for p in MAXIMUM}
EXTRA = {20, 27, 29, 32, 34, 50}
SUMS = (1 << 19)-1
ALL = (1 << 30)-1


@cache
def based(n):
    """Count time-labelled cycles of the first pair by the number of gains."""
    total = Counter()
    for start in range(1, 19):
        ways = Counter({(start, 0): 1})
        for _ in range(n):
            nxt = Counter()
            for (q, g), count in ways.items():
                if q <= 9:
                    nxt[2*q, g] += count
                    if q < 9:
                        nxt[2*q+1, g] += count
                if q >= 9:
                    nxt[1+q%10, g+1] += count
            ways = nxt
        total.update({g: v for (q, g), v in ways.items() if q == start})
    return total


def necklaces(p):
    """Burnside on cyclic sum sequences, not on the coarser gain words."""
    counts = Counter()
    for d, number in Counter(gcd(i, p) for i in range(p)).items():
        for g, n in based(d).items():
            counts[g*(p//d)] += number*n
    check(all(n % p == 0 for n in counts.values()), "rotation count")
    return {g: n//p for g, n in counts.items()}


def excluded(p, bits):
    return any(bits in (pattern*(2*p//len(pattern))) for pattern in OMIT.get(p, ()))


def pack(mode, a, c):
    return (4+2*(a+1) if mode == "H" else -2*a)+c


def letter(u):
    return ("O", -(u//2), u % 2) if u < 4 else ("H", (u-4)//2-1, u % 2)


def encode(s, word):
    return bytes(pack(mode, a, c) for mode, (a, c) in
                 zip(paired.modes(s), decimal_depth.unpack(s, word), strict=True))


def table():
    """19 outer sums, the empty word, then ten single-digit words."""
    result = []
    for u in range(26):
        mode, a, c = letter(u)
        moves = [0]*30
        for q, paths in paired.local(10, mode, (a, c)).items():
            for r, *_ in paths:
                moves[q] |= 1 << r
        for q in range(19, 30):
            m = 1 if q == 19 else 10
            z = (0 if m == 1 else 2*(q-20))+a*m+c
            size = m*(10 if mode == "H" else 1)
            if 0 <= z < size:
                k = 19 if size == 1 else (z+20 if size == 10 else z//10+z%10)
                moves[q] = 1 << k
        result.append(moves)
    return result


TABLE = table()


@cache
def pre(u, dest):
    return sum(1 << q for q, mask in enumerate(TABLE[u]) if mask & dest)


def possible(row, target=ALL):
    for u in reversed(row):
        target = pre(u, target)
        if not target:
            break
    return target


@cache
def forward(u, starts):
    out = 0
    for q, moves in enumerate(TABLE[u][:19]):
        if (starts >> q) & 1:
            out |= moves
    return out


@cache
def incoming(u, starts):
    mode, a, c = letter(u)
    result = [[] for _ in range(19)]
    for q, paths in paired.local(10, mode, (a, c)).items():
        if (starts >> q) & 1:
            for r, (h, b), *_ in paths:
                result[r].append((q, pack(mode, h, b)))
    return result


def short_center(row):
    """Direct arithmetic with leading zeros retained after each step."""
    for z in range(-1, 10):
        x = "" if z == -1 else str(z)
        for u in row:
            mode, a, c = letter(u)
            y = int(x or "0")+int(x[::-1] or "0")+a*10**len(x)+c
            width = len(x)+(mode == "H")
            if not 0 <= y < 10**width:
                break
            x = str(y).zfill(width) if width else ""
        else:
            return True
    return False


def rows(row, closed, emit):
    """Reverse the walk, pruning via the *suffix* of the next cut.

    A closed row has no such filter. An open row need not start and
    finish with the same sum. It must be able to contain some center.
    """
    starts = possible(row) & SUMS
    child = bytearray(len(row))
    edges = [None]*len(row)

    def walk(i, end, mask):
        if i < 0:
            emit(bytes(child))
            return
        for q, u in edges[i][end]:
            m = ALL if closed else pre(u, mask)
            if m:
                child[i] = u
                walk(i-1, q, m)

    for first in (range(19) if closed else [None]):
        live = starts if first is None else starts & (1 << first)
        for j, u in enumerate(row):
            if not live:
                break
            edges[j] = incoming(u, live)
            live = forward(u, live)
        if first is not None:
            live &= 1 << first
        while live:
            walk(len(row)-1, (live & -live).bit_length()-1, ALL)
            live &= live-1


@cache
def forbidden():
    """Four adjacent pairs cannot be completed at any finite width."""
    pairs = (bytes([25, 0]), bytes([25, 1]), bytes([4, 2]), bytes([4, 3]))
    for pair in pairs:
        children = []
        rows(pair, False, children.append)
        check(not short_center(pair) and children == [pair], "two-step obstruction")
    return pairs


def audit(frontier, extra):
    """Exclude one more match without placing any bound on the input width."""
    raw = active = 0
    seen = set()
    queue = []

    def enqueue(row):
        if row not in seen and not any(f in row for f in forbidden()):
            seen.add(row)
            queue.append(row)

    def final(row):
        nonlocal raw, active
        raw += 1
        if extra:
            if possible(row) & SUMS:
                # The orbit before the final row still has a fixed
                # time origin. Look for a closed extension in that phase.
                s = "".join("1" if u >= 4 else "0" for u in row)
                w = "".join(chr(97+u-4*(u >= 4)) for u in row)
                check(not decimal_depth.extendible(s, w), "further closed row")
            return
        for i in range(len(row)):
            v = row[i:]+row[:i]
            if possible(v):
                active += 1
                enqueue(v)

    for s, w in frontier:
        row = encode(s, w)
        check(possible(row) & SUMS, "invalid frontier")
        rows(row, True, final)
    initial = len(seen)
    while queue:
        v = queue.pop()
        if possible(v) >> 19:
            check(not short_center(v), "realizable center")
        rows(v, False, enqueue)
    return dict(children=raw, phases=active, distinct=initial, centers=len(seen))


def excluded_count(p, word):
    """Burnside once more, restricting to one fixed phase of a binary word."""
    bits = (word*p)[:p]
    total = size = 0
    for shift in range(p):
        if bits != bits[shift:]+bits[:shift]:
            continue
        size += 1
        for start in range(1, 19):
            ways = Counter({start: 1})
            for b in bits[:gcd(p, shift)]:
                nxt = Counter()
                for q, n in ways.items():
                    if b == "0" and q <= 9:
                        nxt[2*q] += n
                        if q < 9:
                            nxt[2*q+1] += n
                    if b == "1" and q >= 9:
                        nxt[1+q%10] += n
                ways = nxt
            total += ways[start]
    check(total % size == 0, "restricted rotations")
    return total//size


def parse(lines, p):
    roots = necklaces(p)
    skip = sum(excluded_count(p, word) for word in OMIT.get(p, ()))
    height = MAXIMUM[p]-int(p in EXTRA)
    cuts = []
    counts = Counter()
    widths = []
    *body, last = lines
    for line in body:
        tag, a, b = line.split()
        if tag == "F":
            check(len(a) == p and not excluded(p, a), "unexpected growth word")
            cuts.append((a, b))
        elif tag == "R":
            check(int(a) not in counts and int(b) > 0, "gain index")
            counts[int(a)] = int(b)
        else:
            check(tag == "L" and int(a) == len(widths)+1 and int(b) > 0, "depth index")
            widths.append(int(b))
    n = sum(roots.values())
    check(counts == roots and len(widths) == height and widths[0] == n-skip and
          widths[-1] == len(cuts), "outer census or height")
    work = sum(widths)
    check(last == f"D {p} {n} {skip} {height} {work} {len(cuts)}", "layer totals")
    stats = dict(outer_cycles=n, omitted=skip, retained=work, depth=height, paths=len(cuts))
    return sorted(cuts), stats


def search(folder, cache_dir, capacity=50331648):
    chunks = []
    for p, k in MAXIMUM.items():
        scans = []
        for direction in range(2):
            print('CUDA', p, 'inverse' if direction else 'forward', flush=True)
            options = (str(p), str(k-(p in EXTRA)), str(direction), str(capacity), *OMIT.get(p, ()))
            text = native(folder/"cuda_exterior", options, "", cache_dir)
            lines = text.splitlines()
            parse(lines, p)
            scans.append(sorted(s for s in lines if s.startswith("F "))+
                         [s for s in lines if not s.startswith("F ")])
        check(scans[0] == scans[1], "opposite time directions disagree")
        chunks.extend(scans[0])
    return "\n".join(chunks)+"\n"


def examples():
    """Compute the gains, exact depth and next pair by ordinary arithmetic."""
    from scripts.return_seeds import step
    for p, line in zip(MAXIMUM, SEEDS.read_text().splitlines(), strict=True):
        tag, seed = line.split()
        if p in (29, 34):
            path = ROOT/"results"/f"decimal_{MAXIMUM[p]}.txt"
            check(seed == path.name, "unexpected source")
            seed = path.read_text().strip()
        check(tag == str(p) and seed.isascii() and seed.isdigit() and
              seed[0] != "0" and len(seed) >= 2*MAXIMUM[p]+2, "start")
        x, s = seed, ""
        for _ in range(p):
            y = "".join(map(str, step(10, tuple(map(int, x)))))
            s += str(len(y)-len(x))
            x = y
        d = MAXIMUM[p]
        diff = seed[d]+seed[-1-d]+x[d]+x[-1-d]
        check(not excluded(p, s), "exceptional schedule")
        w = end_witness.Witness(10, d, len(seed), s, diff, f"DecimalExterior.P{p}",
                                "orbit", "decimal_exterior", SEEDS, REPORT)
        if p == 34:
            w = decimal_depth.decimal_record.WITNESS
            check((w.width, w.pattern) == (d, s), "34-step example")
        # Cross-check with a fixed-width divide-and-conquer implementation.
        check(w.record(seed)[0] == x, "orbit")
        yield p, seed, x, w


def verify(data, folder=None):
    results = []
    stream = iter(data.splitlines())
    check(not necklaces(1), "one step")
    check(len(MAXIMUM) == 51 and max(MAXIMUM.values()) == 21144, "range or threshold")
    for p, seed, last, w in examples():
        group = []
        for line in stream:
            group.append(line)
            if line.startswith("D "):
                break
        cuts, stats = parse(group, p)
        check(group[:len(cuts)] == [f"F {s} {t}" for s, t in cuts], "frontier order")
        stats.update(audit(cuts, p in EXTRA))
        if folder:
            request = f"{p} {int(p in EXTRA)} {len(cuts)}\n"
            request += "".join(f"{a} {b}\n" for a, b in cuts)
            r = native(folder/"decimal_exterior", (), request, None)
            raw, phases, centers, _ = map(int, r.split())
            check((raw, phases, centers) ==
                  (stats["children"], stats["phases"], stats["centers"]), "native center audit")
        results.append(dict(steps=p, maximum=w.width, initial=len(seed), final=len(last),
                            gains=w.pattern, next_pair=w.first_difference, **stats))
        print(p, w.width, stats["outer_cycles"], stats["centers"], flush=True)
    check(next(stream, None) is None, "trailing data")
    return dict(start_sha256=sha256(SEEDS.read_bytes()).hexdigest(),
                data_sha256=sha256(data.encode()).hexdigest(), records=results)


def source():
    text = "import DecimalRecord\nimport ExteriorBarrier\nimport ExteriorOrbit\n\n"
    names = []
    for p, seed, last, w in examples():
        if w.module != "DecimalRecord":
            text += w.source(seed).split("\n\n", 1)[1]+"\n"
        else:
            check(w.source(seed) == w.lean.read_text(), "existing proof source")
        depth = (len(last)-1).bit_length()
        text += f"""namespace {w.module}
set_option maxHeartbeats 0
set_option maxRecDepth {max(1024, 2**(depth+1))}
set_option exponentiation.threshold {max(1024, 2**(depth+1))}

theorem nonpalindrome : ∀ i, i ≤ {p} →
    Ordinary.orbit 10 first i ≠ Ordinary.rev 10 (Ordinary.orbit 10 first i) := by
  intro i h
  have len : (widths ++ [{len(last)}]).length = {p}+1 := by decide +kernel
  exact ExteriorOrbit.verify (by decide : 1 < 10) (x:=first)
    (d:={depth}) (ns:=widths ++ [{len(last)}]) (by decide +kernel)
    i (by rw [len]; exact Nat.lt_succ_of_le h)

#print axioms nonpalindrome
end {w.module}

"""
        names.extend([*w.names, w.module+".nonpalindrome"])
    names.extend(["ExteriorBarrier.high", "ExteriorBarrier.low",
                  "ExteriorOrbit.literal", "ExteriorOrbit.verify"])
    return text.rstrip()+"\n", names


def prove(keys, write):
    from scripts import proof_replay
    modules = (*proof_replay.replay.MODULES, "EndAgreement", "DecimalRecord",
               "ImagePairs", "RunShell", "SwitchLayer", "ExteriorBarrier", "ExteriorOrbit", LEAN.stem)
    with TemporaryDirectory() as tmp:
        report = proof_replay.verify(Path(tmp), modules, keys)
    readback = "\n".join(report.pop("statements"))
    for _, seed, _, w in examples():
        start = readback.split("theorem "+w.names[1], 1)[1].split("theorem ", 1)[0]
        pattern = rf"EndAgreement\.Agree _\s+\(OfNat\.ofNat {w.width}\)\s+(\d+)"
        match = re.search(pattern, start)
        check(match and match[1] == seed, "exported initial value")
    inputs = [ROOT/"formal"/(m+".lean") for m in modules]
    inputs.extend([SEEDS, ROOT/"results/decimal_434.txt", ROOT/"results/decimal_21144.txt"])
    report["inputs"] = {str(f.relative_to(ROOT)): proof_replay.replay.digest(f) for f in inputs}
    report["theorems"] = keys
    store(ROOT/"results/decimal_exterior_lean.json", report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--native", action="store_true", help="cross-check the last layers in C++")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--capacity", type=int, default=50331648,
                    help="CUDA slots per frontier (64 bytes each). A full frontier aborts the run.")
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    args = ap.parse_args()
    if args.write and not (args.search or args.lean):
        ap.error("--write requires --search or --lean")
    data = search(args.bin_dir, args.cache, args.capacity) if args.search else DATA.read_text()
    record = verify(data, args.bin_dir if args.search or args.native else None)
    code, names = source()
    write = args.write and args.search
    if write:
        DATA.write_text(data)
        LEAN.write_text(code)
    else:
        check(DATA.read_text() == data and LEAN.read_text() == code, "frontier or proof changed")
    store(REPORT, record, write)
    if args.lean:
        prove(names, args.write)


if __name__ == "__main__":
    main()
