"""Check the sharp 53-step seam bounds, projection and six-column extension."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_laps as laps, decimal_signal as signal  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT / "results/decimal_seam53_lean.json"
REPORT = ROOT / "results/decimal_seam53.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits", "MiddleFlat",
    "MiddleGrowth", "StripStep", "StripChain", "StripDigits", "StripMerge", "DecimalStrip",
    "RunCertificate", "EndAgreement", "StripRead", "SignalBound", "SignalBlock", "SignalUnits",
    "SignalLift", "SignalGates", "SignalOrbit", "SignalSwap", "SignalPrimes", "SignalMirror",
    "DecimalSignal", "SignalAddress", "SignalEncode", "SignalParity", "SignalUpper", "SignalFold",
    "DecimalHidden", "SignalRead", "SignalExamples", "DecimalCross", "SignalPulse", "SignalTurns",
    "SignalTracker", "SignalEleven", "SignalPalette", "SignalStencil", "DecimalTurns",
    "SignalIntegral", "SignalProject", "SignalBoxes", "DecimalProject", "SignalLabel",
    "DecimalSequence", "PanelFive", "PanelSharp", "PanelRow", "PanelRestore", "PanelLayer",
    "PanelOrbit", "PowerBases", "PowerAncestors", "PowerCount", "EvenEntrance", "PositiveSteps",
    "DecimalPanel", "ResetDigit", "ResetSecond", "ResetEvent", "StripPadded", "ExtensionRow",
    "ExtensionCone", "ExtensionStrip", "ExtensionBlock", "SeamRead", "SeamSamples", "SeamReturn",
    "SeamArcs", "SeamMoves", "SeamBarrier", "HexLiteral", "SeamBook", "SeamProject", "SeamSharp",
    "SeamPacked", "SeamLane", "SeamFrame", "SeamInput", "SeamMasks", "SeamMirror", "SeamWord",
    "SeamPhysical", "SeamEnds", "SeamProfile", "SeamSix", "SeamExterior", "SeamRecord",
    "SeamLong", "SeamOptimal", "SeamSeven", "SeamJoin", "SeamPinned", "SeamDisplay",
    "DecimalSeam",
)
KEYS = tuple("DecimalSeam."+name for name in (
    "gap", "exact", "sharp_display", "no_seventh", "real_break", "sharp", "optimal_profiles",
    "physical", "original_join", "recorded_endpoints", "profile_iff", "forced_digits",
    "boundary_iff", "recover_cut", "digits_next", "restore", "leading", "adjacent",
    "seam_of_display", "exhibition", "synchronized", "reflect_all", "successor", "positive",
    "opening", "obstruction", "Bytes.threshold", "Bytes.build", "Bytes.injective", "Bytes.encode",
    "Bytes.departure", "Bytes.same_start", "Bytes.pair_word", "Bytes.long_record",
    "Bytes.long_ends", "Bytes.original_ends", "Bytes.broken", "Bytes.full_record",
    "Bytes.Run.ends", "Bytes.Run.correct", "Bytes.Run.identify", "Bytes.Run.digits",
    "Bytes.start_sums", "Bytes.sides", "Bytes.reversal", "Bytes.local_reflection",
    "Bytes.stripe_ok", "Bytes.closed", "Bytes.concrete", "Bytes.valid", "Bytes.at_input",
    "Bytes.visible", "Bytes.columns", "Bytes.sound", "Bytes.linear", "Bytes.bound",
    "Seven.impossible", "Seven.full", "Six.stack", "Six.checked", "Six.injective", "Six.bit",
    "impossible", "full", "exclusion", "blocked", "sound", "cell_arc", "folded", "from_real",
    "no_reset", "no_loop", "primitive", "glued", "first", "second", "column", "reach", "lengths",
    "ceiling", "finite", "seen", "reference", "attained", "misread", "marked", "sample_start",
    "Read.certify", "Read.readings",
)) + ("DecimalSignal.projection_test", "DecimalSignal.primitive_reading",
      "DecimalStrip.full_cell", "DecimalExtension.Cone.data", "DecimalExtension.From.unique")


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


DEPTH = 55143
P = 53
LONG = b"911499901791998942070000005090006"
PIN = b"989498020106"
PHASE = 47
ANCHOR = 10


def encode(g):
    d, a, c = g
    check(d in (1, 10) and -1 <= a < d and c in (0, 1), "signed gate")
    return 4*(d == 10)+2*(a+1)+c


def letters(gates):
    return "".join(chr(65+encode(g)) for g in gates)


def observed(x, y, j):
    """Read the signed gate from the small *middle*, not the exterior.

    If the middle is empty the high and low carries may be ambiguous.
    All nonempty middles in these checks have fewer than 150 digits.
    """
    a, b = x[j:-j], y[j:-j]
    check(0 < len(a) < 150 and len(b)-len(a) in (0, 1), "middle size")
    high, low = divmod(int(b)-int(a)-int(a[::-1]), 10**len(a))
    g = (10**(len(b)-len(a)), high, low)
    encode(g)
    return g


def orbit(x, n):
    words = [x]
    for _ in range(n):
        words.append(laps.add(words[-1]))
    return words


def track(words, j):
    return [observed(x, y, j) for x, y in zip(words, words[1:])]


def middle_step(x, g):
    d, a, c = g
    return int(x)+int(x[::-1])+a*10**len(x)+c


def signed_failure(x, y, word):
    for g in word:
        z = middle_step(x, g)
        width = len(x)+(g[0] == 10)
        check(0 <= z < 10**width, "illegal reference middle")
        x = str(z).zfill(width).encode()
    check(x == y, "middle return")
    v = middle_step(y, word[0])
    check(v < 0, "unexpected second round")
    return v


def projection(left, right):
    check(len(left) == len(right) == P, "projection sizes")
    check([a[0] for a in left] == [a[0] for a in right] == list(signal.D), "rotation")
    tape = [(d, (a, c), r[1:]) for (d, a, c), r in zip(left, right)]
    options = signal.possible(tape)
    check(options == signal.project(tape), "integer projection disagrees with digit paths")
    forcing = tuple(map(signal.forced, tape))
    v = signal.raw(forcing)
    x = (v+signal.A-1)//signal.A
    y, r = divmod(signal.A*x-v, signal.B)
    residues = sorted(signal.residue_path(forcing, x % 2))
    return dict(primitive=v, candidate=x, quotient=y, remainder=r, mod8=residues,
                solutions=[list(t) for t in options])


def splice(left, right):
    parts = [projection(left[t:t+P], right[t:t+P]) for t in (47, 100)]
    first = left[PHASE:100]
    one = first.copy()
    one[P-PHASE] = left[0]
    repeated = [left[t % P] for t in range(PHASE, 100)]
    parts += [projection(l, right[PHASE:100]) for l in (one, repeated)]
    check([p["solutions"] for p in parts] == [[[8, 0]], [[0, 3]], [], []], "handoff")
    check(all(not p["mod8"] and p["remainder"] and p["quotient"] > 18 for p in parts[2:]),
          "failed splice should fail independent tests")
    return dict(zip(("first", "second", "one_reset", "repeat_left"), parts))


def cut(x, y, j):
    # The nearest non-nine determines the high carry. Here the data
    # are from the exterior, far from the short central word.
    return laps.gate((laps.sums(x, j+64), len(y)-len(x), y[:j+64]), j)


def transplant(ref, phase, middle, prefix, suffix):
    x, d = ref[phase], DEPTH
    first = x[:d]
    last = x[-d:]
    return first[:prefix]+first[-suffix:]+middle+last[:suffix]+last[-prefix:]


def markers(words):
    return all(encode(cut(x, y, 3)) not in (2, 6, 9) or
               encode(cut(x, y, 9)) not in (2, 6, 9) for x, y in zip(words, words[1:]))


def packed_input(x):
    """The literal in SeamExterior stores two decimal digits per hex byte."""
    text = (ROOT/"formal/SeamExterior.lean").read_text()
    parts = re.findall(r'bigHex% "([0-9]+)"(?:\*16\^(\d+))?', text)
    n = sum(len(digits) for digits, _ in parts)
    for digits, shift in parts:
        n -= len(digits)
        check(int(shift or "0") == n, "stamp shift")
    raw = "".join(digits for digits, _ in parts)
    check((raw[::2][::-1]+raw[1::2]).encode() == x, "pinned input differs from Lean stamp")


def literal(lines):
    d = DEPTH
    base = laps.digits(d).read_bytes().strip()
    check(len(base) == 2*d+13 and base.isdigit() and base[0] != 48, "starting integer")
    ref = orbit(base, 153)
    left, right = track(ref, d), track(ref, d+1)
    lines.append(f"reference {letters(left)} {letters(right)}")
    word = left[:P]
    check(left[P] == (1, 0, 0) and word[0] == (1, -1, 0), "first seam change")
    check(ref[P][:d] == base[:d] and ref[P][-d:] == base[-d:], "return")
    inner, after = base[d:-d], ref[P][d:-d]
    failure = signed_failure(inner, after, word)
    check(markers(ref[:P+1]), "reference marks")
    small = transplant(ref, 0, inner, 27, 85)
    short = orbit(small, 153)
    check(track(short, 112) == left and track(short, 113) == right, "two-cut proxy")

    def same(x, t):
        y = ref[t % P]
        return x[:d] == y[:d] and x[-d:] == y[-d:]

    for phase, m, n in ((48, LONG, 135), (0, PIN, 31)):
        x = ref[phase]
        points = orbit(x[:d]+m+x[-d:], n+1)
        check(all(same(y, phase+i) for i, y in enumerate(points[:-1])), "early exterior failure")
        check(not same(points[-1], phase+n+1), "missing exterior failure")
        check(markers(points[:-1]), "unmarked step")
        seq = track(points, d)
        check(seq[:-1] == [word[(phase+i) % P] for i in range(n)] and
              seq[-1] != word[(phase+n) % P], "break point")
        lines.append(f"break {phase} {n+1} {letters(seq[-1:])}")
        if phase:
            check(points[-1][:d-1] == ref[25][:d-1] and points[-1][-d:] == ref[25][-d:] and
                  points[-1][d-1] != ref[25][d-1], "first differing digit")
        else:
            packed_input(points[0])
    tiny = transplant(ref, 48, LONG, 25, 85)
    walk = orbit(tiny, 136)
    check(track(walk, 110) == (word*4)[48:183]+[(1, -1, 1)] and markers(walk), "compact witness")
    src = (ROOT/"formal/SeamSamples.lean").read_text()
    for name, x in (("source", small), ("witness", tiny)):
        check(f"def {name} : Nat :=\n  {x.decode()}\n" in src, "different compact input")
    for name, seq in (("left", left), ("right", right)):
        digits = ",".join(str(encode(e)) for e in seq)
        check(f"def {name} : List Nat :=\n  [{digits}]" in src, "different history")
    return word, dict(depth=d, reference="decimal_55143.txt", block=letters(word),
                      initial_middle=inner.decode(), next_middle=after.decode(),
                      forced_next=failure, boundary=splice(left, right),
                      maximal_middle=LONG.decode(), pinned_middle=PIN.decode(),
                      pinned_first_difference=32,
                      sharp_lengths=[83+(47-p) % P for p in range(P)])


def exclusion(word, phase, n, k, keep, lines):
    """Recheck in reverse pass order with no heuristic pruning."""
    rows = [[(0, 0, word[(phase+t) % P])] for t in range(n)]
    begin = 0
    check(len(keep) == k-1, "wrong exclusion depth")
    for lo, hi in keep:
        rows = laps.lift(rows, lo-begin, hi-begin)
        check(rows is not None, "earlier obstruction")
        begin = lo
    check(laps.lift(rows, 0, len(rows)) is None, "path through final column")
    intervals = " ".join(f"{a} {b}" for a, b in keep)
    lines.append(f"open {phase} {n} {k} {intervals}")


def book(module):
    raw = (ROOT/f"formal/{module}.lean").read_text()
    return [int(s, 16) for s in re.findall(r'bigHex% "([a-f0-9]+)"', raw)]


def diagrams(word, phase, n, k, tables):
    """Independently verify the compressed proof, without lifting any graph.

    Each byte selects a subtree by number in a per-row decision diagram.
    Re-intern the nodes across all times and check the one-step implications.
    """
    check(len(tables) == n+1, "table count")
    nodes = [(0,)*19, (1,)*19]
    intern = {x: i for i, x in enumerate(nodes)}
    roots = []
    rows = 0
    for x in tables:
        root = x % 256
        x //= 256
        which = [0, 1]
        for i in range(2, root+1):
            children = [(x >> (8*q)) % 256 for q in range(19)]
            check(max(children) < i, "diagram reference")
            row = tuple(which[j] for j in children)
            if row not in intern:
                intern[row] = len(nodes)
                nodes.append(row)
            which.append(intern[row])
            rows += 1
            x >>= 8*19
        check(not x, "trailing diagram data")
        roots.append(which[root])
    check(roots[0] == 1 and roots[-1] == 0, "endpoints")

    @lru_cache(None)
    def implies(u, v, g, depth):
        if not u or v == 1:
            return
        check(depth > 0, "unproved implication")
        for a, successors in enumerate(laps.choices(g)):
            if src := nodes[u][a]:
                for b, label in successors:
                    implies(src, nodes[v][b], label, depth-1)

    for t, (u, v) in enumerate(zip(roots, roots[1:])):
        implies(u, v, word[(phase+t) % P], k)
    return dict(phase=phase, length=n, columns=k, nodes=rows, distinct=len(nodes)-2)


def extend(old):
    """Product with one column, then repeated simultaneous deletion.

    The native implementation uses a degree queue. Matching survivors are
    checked by counts and by the full six-column return matrix.
    """
    graph = [[(19*u+a, 19*v+b, z) for u, v, g in layer
              for a, opts in enumerate(laps.choices(g)) for b, z in opts] for layer in old]
    while True:
        incoming = [{b for _, b, _ in layer} for layer in graph]
        outgoing = [{a for a, _, _ in layer} for layer in graph]
        kept = [[(a, b, z) for a, b, z in layer
                 if a in incoming[i-1] and b in outgoing[(i+1) % P]]
                for i, layer in enumerate(graph)]
        if all(len(x) == len(y) for x, y in zip(graph, kept, strict=True)):
            return graph
        graph = kept


def matrix(graph):
    # C++ starts at the terminal layer. Here count from each initial vertex.
    states = sorted({a for a, _, _ in graph[ANCHOR]})
    result = []
    for state in states:
        last = {state: 1}
        for layer in graph[ANCHOR:]+graph[:ANCHOR]:
            nxt = defaultdict(int)
            for a, b, _ in layer:
                nxt[b] += last.get(a, 0)
            last = nxt
        result.append([last[s] for s in states])
    return states, result


def multiply(a, b):
    cols = list(zip(*b, strict=True))
    return [[sum(x*y for x, y in zip(row, col, strict=True)) for col in cols] for row in a]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def characteristic(a):
    """Newton identities, in descending order including all zero roots."""
    p, tr, b = [1], [0], a
    for k in range(1, len(a)+1):
        tr.append(trace(b))
        z, r = divmod(-sum(p[i]*tr[k-i] for i in range(k)), k)
        check(not r, "Newton division")
        p.append(z)
        b = multiply(b, a)
    return p


def spectrum(matrix):
    square = multiply(matrix, matrix)
    check(min(map(min, square)) > 0 and trace(matrix) == 426, "primitivity")
    p = characteristic(matrix)
    check(len(p) == 11 and not any(p[-5:]), "characteristic shape")
    f = p[:6]
    vals = [sum(c*t**(5-i) for i, c in enumerate(f)) for t in (1332, 1333)]
    check(vals[0] < 0 < vals[1], "root interval")
    scaled = [c*1024**(5-i) for i, c in enumerate(f)]
    content = gcd(*scaled)
    poly = [c//content for c in scaled]
    check(content == 2**14 and poly[0] == 2**36 and gcd(*poly) == 1, "primitive polynomial")
    # Q(z^2) = -P(z)P(-z). A single dominant term on the unit circle.
    q = [sum((-1)**j*c*poly[2*i-j] for j, c in enumerate(poly)
             if 0 <= 2*i-j < 6) for i in range(6)]
    margin = 2*abs(q[1])-sum(map(abs, q))
    check(margin > 0, "root separation")
    return dict(trace=trace(matrix), trace_square=trace(square),
                min_square=min(map(min, square)), characteristic=p,
                values_at_1332_1333=vals, primitive=poly, graeffe=q, dominance=margin)


def cycles(graph, states):
    """Enumerate the closed one-round paths, rotated back to phase zero."""
    layers = graph[ANCHOR:]+graph[:ANCHOR]
    for root in states:
        viable = {root}
        paths = []
        for layer in reversed(layers):
            adj = defaultdict(list)
            for a, b, _ in layer:
                if b in viable:
                    adj[a].append(b)
            paths.append(adj)
            viable = adj.keys()
        paths.reverse()

        def walk(t, v):
            if t == P:
                check(v == root, "closure")
                yield []
            else:
                for y in paths[t][v]:
                    for suffix in walk(t+1, y):
                        yield [v]+suffix

        for seq in walk(0, root):
            yield seq[-ANCHOR:]+seq[:-ANCHOR]


def pair_sum(state, j):
    return state//(19**(5-j)) % 19


def loop_data(word, seq):
    labels = []
    for z, x, y in zip(word, seq, seq[1:]+seq[:1], strict=True):
        row = [z]
        for j in range(6):
            links = [v for b, v in laps.choices(row[-1])[pair_sum(x, j)]
                     if b == pair_sum(y, j)]
            check(len(links) == 1, "ambiguous signed gate")
            row.append(links[0])
        labels.append(row)
    # Each pair of boundary histories is tested independently. In
    # particular, a closed graph path must also pass the open mod-8 test.
    tapes = list(zip(*(labels[PHASE:]+labels[:PHASE]), strict=True))
    for j in range(6):
        q = pair_sum(seq[PHASE], j)
        tape = [(u[0], u[1:], v[1:]) for u, v in zip(tapes[j], tapes[j+1], strict=True)]
        check(signal.project(tape) == signal.possible(tape) == [(q, q)], "inner projection")
    return labels


def loops(word, graph, states, expected):
    flagged = []
    count = Counter()
    paths = sorted(cycles(graph, states))
    check(len(paths) == expected == len(set(map(tuple, paths))), "return count")
    for s in paths:
        labels = loop_data(word, s)
        if all(any(encode(z) not in (2, 6, 9) for z in gates) for gates in labels):
            flagged.append((s, labels))
            count[s[0]] += 1
    check(flagged[0][0][0] == flagged[1][0][0] == 38254304, "pinned bit input")
    check(len(flagged) == 414 and count[38254304] == 144, "flagged paths")
    check([pair_sum(38254304, j) for j in range(6)] ==
          [a+b-96 for a, b in zip(PIN[:6], reversed(PIN))], "middle sums")
    gates = (ROOT/"formal/SeamSix.lean").read_text()
    packed = [(int(a), int(b)) for a, b in
              re.findall(r"\(([0-9]+),([0-9]+)\)", gates.partition("def atRow")[0])]
    witnesses = [(x, sum(encode(g)*32**i for i, g in enumerate(row)))
                 for s, labels in flagged[:2] for x, row in zip(s, labels, strict=True)]
    check(packed == witnesses, "Lean paths")
    check([encode(labels[43][-1]) for s, labels in flagged[:2]] == [3, 1], "bit not visible")
    return dict(one_turn=expected, projections=expected*6, marked=len(flagged),
                pinned_marked=count[38254304], bit_phase=43)


def recurrent(word, lines):
    graph = [[(0, 0, g)] for g in word]
    core = []
    for k in range(1, 8):
        graph = extend(graph)
        vs = sum(len({u for u, _, _ in layer}) for layer in graph)
        edges = sum(map(len, graph))
        core.append([vs, edges])
        lines.append(f"ring {k} {vs} {edges}")
        if k == 6:
            states, transfer = matrix(graph)
            lines.append(" ".join(map(str, ["anchor", ANCHOR, *states])))
            lines.extend("column "+" ".join(map(str, c)) for c in zip(*transfer, strict=True))
            data = spectrum(transfer)
            paths = loops(word, graph, states, data["trace"])
    check(core[-1] == [0, 0], "seventh column")
    return dict(sizes=core, anchor=ANCHOR, states=states, matrix=transfer, loops=paths,
                spectrum=data)


def verify(native=False):
    lines = []
    word, data = literal(lines)
    exclusion(word, 47, 84, 12, [(0, 84)]*4+[(0, 76), (0, 71), (1, 63)]+
              [(1, 59)]*3+[(3, 58)], lines)
    exclusion(word, 29, 125, 7, [(0, 125)]*4+[(0, 123), (0, 116)], lines)
    data["barriers"] = [diagrams(word, 47, 84, 12, book("SeamBook")),
                        diagrams(word, 29, 125, 7, book("SeamSeven"))]
    data["recurrent"] = recurrent(word, lines)
    if native:
        result = laps.decimal_bounds.run("decimal_seam53", source=laps.digits(DEPTH))
        check(result.splitlines() == lines, "native seam calculation")
    return data


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = verify(args.native)
    store(REPORT, data, args.write)
    print("Verified both barriers, 53 phases and", data["recurrent"]["loops"]["projections"],
          "one-column projections.", flush=True)
    if args.lean:
        with TemporaryDirectory() as folder:
            replay(args.write, Path(folder))


if __name__ == "__main__":
    main()
