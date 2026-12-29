"""Find ambiguity in the phase of an active decimal high carry record.

Use a direct five-column automaton, then independent lifts along the two
time axes. The native proof first restricts the automaton at four columns.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from functools import cache
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_collision as co, decimal_laps as laps  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


RUNS = tuple(map(len, co.GROWTH.split("0")[:-1]))
HALF = 16
STEP = 2*HALF
LEFT, RIGHT, END = 48, 112, 160
BASE = 1 << STEP
ENGINE = ROOT/"build/native/decimal_alignment"
REPORT = ROOT/"results/decimal_alignment.json"


@cache
def options(x, gains):
    """A group ends with a flat. Save all gates entering the second sum."""
    trail = []
    for _ in range(gains):
        m = co.heads(x, 10)
        check(set(m) == {0}, "growth step")
        x, g = m[0]
        trail.append(g)
    return {d: (y, (*trail, g)) for d, (y, g) in co.heads(x, 1).items()}


def complement(x, w):
    return 360-x, w.translate(str.maketrans("01", "10"))


def coarse(r, end=END, left=LEFT, right=RIGHT):
    """Keep the central interval of every supported word, both orientations."""
    check(0 < r <= HALF and 0 <= left < right <= end, "phase window")
    root, apply, trim, release = co.inner_sets(5)
    def image(u, trail):
        for g in trail:
            u = apply(u, g)
            if not u:
                break
        return u

    current = [(x, y, root, root) for x in range(9) for y in range(19) if y != 9]
    graph = []
    for t in range(end):
        a, b = RUNS[t % STEP], RUNS[(t+r) % STEP]
        dest = {}
        layer = []
        for x, y, p, q in current:
            u, v = options(x, a), options(y, b)
            edge = [-1, -1]
            for bit, (i, l) in u.items():
                if bit not in v or not (m := image(p, l)):
                    continue
                j, h = v[bit]
                if n := image(q, h):
                    edge[bit] = dest.setdefault((i, j, m, n), len(dest))
            if t >= left:
                layer.append((19*x+y, *edge))
        if t >= left:
            graph.append(layer)
        current = list(dest)
        trim()
    release()
    # Remove edges without the required right margin. Prefix support is
    # automatic since every state was constructed from a reachable one.
    ok = set(range(len(current)))
    for row in reversed(graph[right-left:]):
        ok = {j for j, (_, l, h) in enumerate(row) if l in ok or h in ok}
    tails = {i: {0} for i in ok}
    for d, row in enumerate(reversed(graph[:right-left])):
        new = {}
        for j, (_, u, v) in enumerate(row):
            words = set(tails.get(u, ()))
            if v in tails:
                words.update(w+(1 << d) for w in tails[v])
            if words:
                new[j] = words
        tails = new
    z = {(graph[0][i][0], format(w, f"0{right-left}b")) for i, a in tails.items() for w in a}
    return z | {complement(x, w) for x, w in z}

def segment(x, w, phase):
    """Read a side at its own phase. All inner values are initially free."""
    graph = []
    for j, letter in enumerate(w):
        a = RUNS[(phase+j) % STEP]
        q, gates = options(x, a)[int(letter)]
        for g in gates:
            graph.append([(0, 0, co.signed(g))])
        x = q
    return x, graph



@cache
def pair_moves(g):
    # The rightmost two sums are a single 361-bit support mask.
    return tuple(co.tiles(g)[j//8][1 << (j % 8)] for j in range(361))


def forward(m, g):
    if m.bit_count() < 12:
        vals, result = pair_moves(g), 0
        while m:
            result |= vals[(m & -m).bit_length()-1]
            m &= m-1
        return result
    t, result = co.tiles(g), 0
    for i, v in enumerate(m.to_bytes(46, "little")):
        if v:
            result |= t[i][v]
    return result


def supports(graph, k):
    for _ in range(k-3):
        graph = laps.lift(graph, 0, len(graph))
        if graph is None:
            return False
    viable = dict.fromkeys((u for u, _, _ in graph[0]), (1 << 361)-1)
    for row in graph:
        nxt = defaultdict(int)
        for u, v, g in row:
            if b := viable.get(u):
                nxt[v] |= forward(b, co.encode(g))
        if not any(nxt.values()):
            return False
        viable = nxt
    return True

def filter_paths(z, r, k):
    out = set()
    for x, w in z:
        if x//19 >= 9:
            continue
        if supports(segment(x//19, w, LEFT)[1], k) and supports(segment(x % 19, w, LEFT+r)[1], k):
            out.add((x, w))
            out.add(complement(x, w))
    return out


def skip(x, w, at):
    for j, bit in enumerate(w):
        x = options(x, RUNS[(at+j) % STEP])[int(bit)][0]
    return x


def edges(z, r, hop=STEP):
    result = {}
    for x, w in z:
        a = skip(x//19, w[:hop], LEFT)
        b = skip(x % 19, w[:hop], LEFT+r)
        result[x, w] = (x, w[:-hop]), (19*a+b, w[hop:])
    return result


def core(z, r):
    """Join adjacent windows by their overlap and iteratively remove dead ends."""
    graph = edges(z, r)
    rounds = 0
    while graph:
        src = {a for a, _ in graph.values()}
        dst = {b for _, b in graph.values()}
        new = {k: e for k, e in graph.items() if e[0] in dst and e[1] in src}
        if len(new) == len(graph):
            break
        rounds += 1
        graph = new
    return set(graph), rounds


def extend(z, r):
    graph = edges(z, r)
    tails = defaultdict(list)
    for (_, w), (src, _) in graph.items():
        tails[src].append(w[-STEP:])
    return {(x, w+y) for (x, w), (_, end) in graph.items() for y in tails[end]}

def stages(z, r):
    """The half-width of the margin grows by 32 after every pruning round."""
    for k, n in ((5, 64), (7, 64), (7, 96), (7, 128), (8, 128), (9, 128)):
        if not z:
            break
        if len(next(iter(z))[1]) != n:
            z = extend(z, r)
        check(z and all(len(w) == n for _, w in z), "extension lost all overlaps")
        before = len(z)
        if k > 5:
            z = filter_paths(z, r, k)
        valid = len(z)
        z, rounds = core(z, r)
        yield (r, k, n, before, valid, rounds), z
    check(not z, "a phase still survives at nine columns")


def encode_stage(label, z):
    head = "stage "+" ".join(map(str, (*label, len(z))))+"\n"
    return head+"".join(f"{x} {w}\n" for x, w in sorted(z))


# Whole 53-step blocks, sums at the first row, bits at the innermost end.
SAMPLES = (
    (5, (12, 12, 4, 12, 9, 6),
     17311822225748888098154931474103581208996505337250591767625776302461316992413772),
    (5, (12, 16, 12, 4, 11, 10, 6),
     5248084388783796128558636574976391567829302455401866292310835006810794275500615),
    (5, (15, 7, 7, 5, 4, 9, 13),
     926632081415634216477362981374449089569970692794285877091904184148678499488011),
    (2, (12, 14, 9, 6, 11, 18, 9, 4),
     37094055566708985563623688548363),
    (2, (6, 17, 10, 15, 8, 17, 3, 9),
     41521018229802424466611573395719),
    (2, (18, 12, 17, 8, 18, 8, 16),
     3803223469463466033823696826446),
    (2, (13, 15, 14, 11, 16, 9, 6),
     25521847312504465687833217634752),
)
# For each offset the earlier word is the later word advanced by r flat steps.
PAIRS = {7: (3, 4), 12: (5, 6), 16: (2, 1)}


def cycle(sample):
    blocks, start, inputs = sample
    check(0 <= inputs < 1 << (53*blocks), "wrong input length")
    sums = start
    highs = ""
    lows = ""
    for i in reversed(range(blocks)):
        row = co.run(sums, inputs >> (53*i) & ((1 << 53)-1))
        sums = tuple(row["end"])
        highs += format(row["word"], "032b")
        lows += row["tape"]
    check(sums == start, "the inner sums did not close")
    length = len(highs)
    h = int(highs, 2)
    den = ((1 << length)-1)//gcd(h, (1 << length)-1)
    period = (highs+highs).index(highs, 1)
    return dict(blocks=blocks, start=list(start), inputs=inputs, low=int(lows, 2), high=h,
                high_bits=highs, period=period, denominator=den)


def rotate(w, i):
    i %= len(w)
    return w[i:]+w[:i]


def witnesses():
    rows = list(map(cycle, SAMPLES))
    check(rows[0]["period"] == 80 and len(rows[0]["start"]) == 6, "short period")
    for r, (a, b) in PAIRS.items():
        size = 160 if r == 16 else 64
        check(rows[a]["high_bits"] == rotate(rows[b]["high_bits"], r), "phase mismatch")
        for i in (a, b):
            check(rows[i]["period"] == size and rows[i]["denominator"] == 2**(size//2)+1,
                  "wrong order")
    check(gcd(2**80+1, 2**32+1) == 1, "exceptional orders")
    return rows


def sample_windows(r, size):
    """Both high words are read from their own phase zero. Move to phase
    LEFT in A and LEFT+r in B before recording the sums in the window.
    """
    rows = witnesses()
    a, b = (rows[i] for i in PAIRS[r])
    n = a["period"]
    check(n == b["period"] and n % STEP == 0, "mismatched cycles")
    result = set()
    wa, wb = a["high_bits"], b["high_bits"]
    for j in range(LEFT, LEFT+n, STEP):
        x = skip(a["start"][0], (wa*3)[:j], 0)
        y = skip(b["start"][0], (wb*3)[:j+r], 0)
        w = (rotate(wa, j)*(size//n+1))[:size]
        check(w == (rotate(wb, j+r)*(size//n+1))[:size], "phase witness")
        result.add((19*x+y, w))
        result.add(complement(19*x+y, w))
    return result


def classify(z, r, k):
    expected = set()
    if r in PAIRS and k <= len(SAMPLES[PAIRS[r][0]][1]):
        expected = sample_windows(r, 128)
    check(z == expected, "incomplete classification")
    if not z:
        return
    graph = edges(z, r)
    # Check both uniqueness of the continuation and the period of each orbit.
    src = {a for a, b in graph.values()}
    dst = {b for a, b in graph.values()}
    check(src == dst and len(src) == len(z), "non-unique phase overlap")
    check(len({w for x, w in z}) == len(z), "coincident windows")


def summarize(r, stream, native=None):
    lines = []
    margins = LEFT
    survivors = {}
    maximum = 0
    for tag, z in stream:
        shift, k, length, before, valid, rounds = tag
        check(r == shift, "offset changed")
        margins += rounds*STEP
        block = encode_stage(tag, z)
        if native is not None:
            check(native.startswith(block), "native window mismatch")
            native = native[len(block):]
        lines.append(dict(columns=k, bits=length, tested=before, supported=valid,
                          rounds=rounds, retained=len(z), margin=margins,
                          window=length+2*margins,
                          sha256=sha256(block.encode("ascii")).hexdigest()))
        if length == 128:
            classify(z, r, k)
            if z:
                survivors[k] = len(z)
                maximum = k
        if not z:
            check(maximum+1 == k or not maximum and k == 7, "unexpected exclusion")
    check(lines and lines[-1]["retained"] == 0 and not native, "unfinished classification")
    check(maximum == ({7: 8, 12: 7, 16: 7}.get(r, 0)), "unexpected surviving shift")
    return dict(offset=r, stages=lines, overlaps={str(k): c for k, c in survivors.items()})


def evaluate(r, native=False):
    data = subprocess.check_output([ENGINE, str(r)], text=True) if native else None
    return summarize(r, stages(coarse(r), r), data)


def report(proofs):
    check([p["offset"] for p in proofs] == list(range(1, 17)), "missing phase")
    rows = witnesses()
    # Project all 32 phases onto ordinary binary records. No single
    # record may have three phases since the set of offsets is sum-free.
    shifts = set(PAIRS) | {STEP-i for i in PAIRS}
    check(not any((a+b) % STEP in shifts for a in shifts for b in shifts), "third phase")
    lengths = {}
    for k in (7, 8, 9):
        lengths[str(k)] = max(s["window"] for p in proofs for s in p["stages"]
                              if s["columns"] <= k)
    return dict(growth=co.GROWTH, runs=list(RUNS), samples=rows,
                pairs={str(i): list(v) for i, v in PAIRS.items()}, windows=lengths, cases=proofs)


LEAN = ROOT/"results/decimal_alignment_lean.json"
MODULES = co.MODULES[:-1]+("CodeAlignment",)
KEYS = tuple("DecimalCoding.Alignment."+key for key in (
    "six_closes", "sevenA_closes", "sevenB_closes", "eightA_closes", "eightB_closes",
    "altA_closes", "altB_closes", "six_order", "seven_order", "eight_order", "alt_order",
    "phases", "denominators",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS), axioms=["propext", "Quot.sound"])
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def main():
    from tempfile import TemporaryDirectory
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--native", action="store_true")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--offset", type=int, choices=range(1, 17))
    args = parser.parse_args()
    if args.offset and args.write:
        parser.error("a partial run cannot write the report")
    if args.offset:
        saved = json.loads(REPORT.read_text())
        check(evaluate(args.offset, args.native) == saved["cases"][args.offset-1], "offset")
        print("Verified offset", args.offset, flush=True)
    else:
        proofs = []
        for r in range(1, 17):
            proofs.append(evaluate(r, args.native))
            print("Verified offset", r, flush=True)
        store(REPORT, report(proofs), args.write)
    if args.lean:
        with TemporaryDirectory() as folder:
            replay(args.write, Path(folder))


if __name__ == "__main__":
    main()
