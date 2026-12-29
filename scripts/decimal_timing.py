"""Recover the phase of the 53-step decimal word from low carry readings."""
from __future__ import annotations

import argparse
from collections import defaultdict
from functools import cache
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_entropy as entropy, decimal_laps as laps  # noqa: E402
from scripts import decimal_signal as signal  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


W = entropy.W
P = len(W)
D = tuple(10**int(c) for c in W)
MINIMUM = 68
ENGINE = ROOT/"build/native/decimal_timing"
REPORT = ROOT/"results/decimal_timing.json"
CERTIFICATE = ROOT/"results/decimal_timing.txt"


def shared(depth, start, other, advance, root):
    """Enumerate common carry words. Take the first bit to be one.

    A transition is marked by the change in low carry, so both stored
    sets of vectors must undergo an identical orientation change.
    """
    states = {(root, root): {1}}
    for t in range(2*P):
        a, b = D[(start+t) % P], D[(other+t) % P]
        nxt = defaultdict(set)
        for (x, y), words in states.items():
            for flip, (p, q) in enumerate(zip(advance(x, a), advance(y, b), strict=True)):
                if p and q and (flip or depth > 2):
                    nxt[p, q].update(2*z+((z & 1) ^ flip) for z in words)
        if not nxt:
            return
        yield t+2, (nxt.values() if t+2 >= MINIMUM else ())
        states = nxt


def enumeration(depth):
    root, apply, release, _ = entropy.rules(depth)
    advance = cache(apply)
    limits, tapes = [], defaultdict(list)
    try:
        for r in ([0] if depth == 2 else range(1, P//2+1)):
            row = []
            for i in (range(P) if depth == 4 else [0]):
                j = (i+r) % P
                last = 1
                for last, values in shared(depth, i, j, advance, root):
                    if (depth == 4 and last >= MINIMUM) or (depth == 3 and last == 2*P+1):
                        for w in sorted(set.union(*values)):
                            tapes[last].append((i, j, format(w, f"0{last}b")))
                row.append(last)
            limits.append(row)
        return limits, dict(tapes)
    finally:
        advance.cache_clear()
        release()


# Each pair has the same readings but different growth phases. The inner
# high input is packed most significant bit first, one bit per transition.
SAMPLES = (
    ("101010101101010110100101010101010110101011010101011010101010"
     "10010101001011010101010101001010100101010100101",
     (0, [0, 9, 5], 15901578237318013957310546710656),
     (25, [7, 17, 15], 167203440103704913522580261442)),
    ("101011010101010001010101001010110101010101010101010110101010"
     "10100101010010101101",
     (15, [6, 14, 0, 0], 113494773641744312434688),
     (35, [5, 4, 6, 0], 56848709695037390192640)),
    ("100110100101010101010101010101101010101010101011010101011101"
     "0010101010101",
     (20, [5, 0, 8, 4, 3], 2071241919662988984320),
     (37, [7, 5, 16, 1, 9], 3247371178421920989184)),
    ("100101001010101010101010101011010101010101010110101010111010"
     "010101010101",
     (21, [7, 8, 6, 17, 1, 17, 11], 1863698070194362515456),
     (38, [7, 9, 9, 17, 1, 12, 9], 1778472099956194803712)),
    ("100101001010101010101010101011010101010101010110101010111010"
     "01101010",
     (21, [7, 8, 6, 17, 1, 17, 12, 10, 10, 12, 7, 11, 0, 0, 9, 15], 3458931639587962880),
     (38, [7, 17, 0, 15, 13, 10, 3, 9, 0, 0, 0, 0, 0, 0, 0, 0], 86270267279463)),
)
CUT = 54
INTEGERS = (
    (10, "16207479789996589959999999999999999999999999999999999962903999000"
         "00034100400000000000000000000000000000000000370960009996879758025"),
    (27, "15121687782749499989079959999999999999999999999999999964922993900"
         "00109200400000000000000000000000000000350770060999949472878852215"),
)

THRESHOLDS = {68: 17, 69: 8, 73: 6, 74: 5}


def first(phase, readings):
    """The last reading constrains the last sum, with no outgoing edge."""
    graph = []
    for t in range(len(readings)-1):
        c, e = map(int, readings[t:t+2])
        d = D[(phase+t) % P]
        moves = laps.choices((d, d*c-1, c))
        graph.append([(q, r, g) for q, edges in enumerate(moves) if q != 9 and c == (q < 9)
                      for r, g in edges if r != 9 and e == (r < 9)])
    return graph


def exclude(phase, w, depth, windows):
    """Forgetting outside layers weakens restrictions. Demand an empty lift."""
    check(5 <= depth <= THRESHOLDS[len(w)], "exclusion width")
    check(len(windows) == 2*(depth-1) and windows[:2] == [0, len(w)-1], "window count")
    graph = first(phase, w)
    start = 0
    for lo, hi in zip(windows[2::2], windows[3::2], strict=True):
        graph = laps.lift(graph, lo-start, hi-start)
        check(graph is not None, "labelled exclusion too late")
        start = lo
    check(laps.lift(graph, 0, len(graph)) is None, "path still supported")


def flip_word(bits):
    return "".join(str(int(a != b)) for a, b in zip(bits, bits[1:]))


def certify(text):
    """Derive every prefix again by independent trie enumeration."""
    lines = iter(text.splitlines())
    alt, _ = enumeration(2)
    limits, loops = enumeration(3)
    four, tapes = enumeration(4)
    check(next(lines) == f"alternating {alt[0][0]}" and alt == [[23]], "alternation")
    for r in range(1, P//2+1):
        for label, row in (("three", limits[r-1]), ("four", four[r-1])):
            check(next(lines).split() == [label, str(r), *map(str, row)], "phase limits")
    check(max(map(max, four)) == 80, "four-column upper bound")
    words = loops[2*P+1]
    check(len(words) == 6 and {(i, j) for i, j, _ in words} == {(0, 25)}, "third column")
    changes = {flip_word(w[:P+1]) for _, _, w in words}
    check(len(changes) == 1, "undetermined changes")
    changes, = changes
    check(changes.count("1") == 47 and int(changes, 2) == 8989461039280119, "loop orientation")
    for i, j, w in sorted(words):
        check(next(lines) == f"loop {i} {j} {w}", "third-column word")
    histogram = {}
    for n, width in THRESHOLDS.items():
        hits = defaultdict(int)
        for i, j, w in sorted(tapes[n]):
            label, a, b, bits, side, k, *windows = next(lines).split()
            check((label, a, b, bits) == ("stop", str(i), str(j), w), "missing record")
            check(side in ("0", "1") and int(k) <= width, "exclusion condition")
            exclude((i, j)[int(side)], w, int(k), list(map(int, windows)))
            hits[int(k)] += 1
        check(max(hits) == width, "largest exclusion width")
        histogram[str(n)] = {str(k): hits[k] for k in sorted(hits)}
    check(next(lines, None) is None, "trailing data")
    return dict(alternating_from_phase_zero=alt[0][0],
                third_column_from_zero_capped_at_107=[r[0] for r in limits],
                first_53_changes=changes, common_107=[w for _, _, w in words],
                fourth_column_max_by_offset=list(map(max, four)),
                exclusions_by_readings_and_first_failed_column=histogram)


def columns(phase, q, inner, bits):
    """Simulate both chains of carries from opposite ends."""
    check(len(inner)+1 == len(bits) and len(q) > 0, "shape")
    high = []
    for t, entry in enumerate(inner):
        check(q[0] != 9 and bits[t] == str(int(q[0] < 9)), "active side")
        c = int(bits[t])
        a = c
        low = []
        for x in q:
            a, digit = divmod(x+a, 10)
            low.append(digit)
        b, upper = int(entry), []
        for j in reversed(range(len(q))):
            if j == 0 and D[(phase+t) % P] == 1:
                high.append(str(b))
            b, digit = divmod(q[j]+b, 10)
            upper.append(digit)
        check(b == 1-c, "outer high carry")
        upper.reverse()
        if D[(phase+t) % P] == 10:
            upper = [9*c]+upper[:-1]
        q = [x+y for x, y in zip(upper, low, strict=True)]
    check(q[0] != 9 and bits[-1] == str(int(q[0] < 9)), "last side")
    return q, "".join(high)


LEAN = ROOT/"results/decimal_timing_lean.json"
MODULES = signal.MODULES[:signal.MODULES.index("SignalRead")+1]+(
    "CodeCell", "CodePack", "CodeConstant", "CodeBound", "CodeReal", "CodeLine",
    "CodeTour", "TimingSamples", "TimingReal",
)
KEYS = (
    "DecimalTiming.pair67", "DecimalTiming.trace_ok", "DecimalTiming.pair3",
    "DecimalTiming.pair4", "DecimalTiming.pair5", "DecimalTiming.pair7",
    "DecimalTiming.pair16", "DecimalCoding.inspect_ok", "DecimalCoding.one",
    "DecimalSignal.later", "DecimalStrip.Fast.gate_eq", "DecimalStrip.Fast.high_eq",
    "DecimalStrip.Fast.low_eq",
)


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def local_pairs():
    rows = []
    for bits, x, y in SAMPLES:
        k = len(x[1])
        check(k == len(y[1]) and 0 <= x[0] < y[0] < P, "different phases")
        paths = []
        for phase, q, g in (x, y):
            inputs = format(g, f"0{len(bits)-1}b")
            end, high = columns(phase, q, inputs, bits)
            if k == 3:
                check(q == end and bits[0] == bits[-1], "not closed")
                flips = flip_word(bits)
                check(flips == flips[:P]*2 and int(flips[:P], 2) == 8989461039280119, "flips")
            paths.append(dict(phase=phase, initial=q, final=end, inner_input=inputs,
                              high_flat_bits=high))
        rows.append(dict(columns=k, common_readings=bits, length=len(bits), paths=paths))
    check([(r["columns"], r["length"]) for r in rows] ==
          [(3, 107), (4, 80), (5, 73), (7, 72), (16, 68)], "sample lengths")
    return rows


def integer(phase, seed, j=CUT):
    """Ordinary unpadded decimal reversal and integer prefix arithmetic."""
    check(len(seed) == 130 and seed == str(int(seed)) and 0 < j < len(seed), "seed")
    readings, growth, sums = [], [], []
    x = seed
    for t in range(MINIMUM):
        y = signal.advance(x)
        d = 10**(len(y)-len(x))
        a, c = signal.gate(x, y, d, j)
        q = int(x[j])+int(x[-1-j])
        check(d == D[(phase+t) % P] and a == d*c-1, "phase or gate")
        check(q != 9 and c == (q < 9), "lost active sum")
        readings.append(str(c))
        growth.append(str(int(d == 10)))
        sums.append(q)
        x = y
    return dict(initial=seed, phase=phase, cut=j, readings="".join(readings),
                growth="".join(growth), first_sums=sums)


def examples():
    rows = [integer(i, x) for i, x in INTEGERS]
    a, b = (r["readings"] for r in rows)
    check(a[:-1] == b[:-1] and a[-1] == "1" and b[-1] == "0", "not sharp")
    check(rows[0]["growth"] != rows[1]["growth"], "same phase")
    return rows


def evaluate(text):
    data = certify(text)
    pairs = local_pairs()
    check(pairs[0]["common_readings"] in data["common_107"], "closed record not found")
    return dict(growth=W, certificate_sha256=sha256(text.encode()).hexdigest(),
                **data, witnesses=pairs, integers=examples())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--native", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    if args.native:
        text = subprocess.check_output([ENGINE], text=True)
    else:
        text = CERTIFICATE.read_text()
    data = evaluate(text)
    if args.write and args.native:
        CERTIFICATE.write_text(text)
    else:
        check(text == CERTIFICATE.read_text(), "certificate changed")
    store(REPORT, data, args.write)
    print("Verified the phase bounds and the two 130-digit examples.", flush=True)
    if args.lean:
        with TemporaryDirectory() as work:
            replay(args.write, Path(work))


if __name__ == "__main__":
    main()
