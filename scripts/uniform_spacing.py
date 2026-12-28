"""Equal growth intervals, sharp gaps and changes of phase in the carry record."""
from __future__ import annotations

import argparse
from fractions import Fraction
from hashlib import sha256
from math import lcm
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import cadence, primitive_spacing as seed, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

MODULES = seed.MODULES + (
    "UniformOrder", "UniformFlow", "UniformScale", "UniformSeries",
    "UniformPrimes", "UniformOrbit", "UniformGrid", "UniformPacking",
    "UniformBound", "UniformRails", "UniformRepeat", "UniformError",
    "UniformLimits", "UniformPhase", "UniformRest", "UniformBorder",
    "UniformRecords", "UniformDigits", "UniformSubtract", "UniformOdd",
    "UniformTheorem", "UniformRatio", "UniformPeriods",
)
KEYS = ["Cadence.Uniform."+name for name in (
    "Actual.bound", "Actual.stable", "Actual.periods", "Actual.fromTurn", "Actual.fromL",
    "Flow.increasing", "Flow.good", "Flow.powerGap", "Flow.exact", "Flow.threshold",
    "Same.flags", "Same.c", "Same.highEq", "Actual.ordinaryPoint", "Actual.growPoint",
    "Rail.except", "Rail.narrow", "Rail.copy", "Rail.repeats", "Rail.threeImpossible",
    "Grid.packed", "Flow.propagate", "Split.improve", "Major.extract", "Rail.limits",
)]
LEAN = ROOT/"results/uniform_spacing_lean.json"
REPORT = ROOT/"results/uniform_spacing.json"


def extension(a, y):
    """Choose the next slopes on a circle away from all endpoints."""
    size = a**len(y)-1
    offset = 0
    for x in y:
        offset = a*(offset+x)
    for j in range(len(y)+1):
        v = ((-offset) % 1+j)/size
        word, turns = [], []
        for x in y:
            word.append(v)
            turn, v = divmod(a*(x+v), 1)
            turns.append(int(turn))
        check(v == word[0] and all(0 <= t < 2*a for t in turns), "cyclic lift")
        if all(2*size*min(x, 1-x) >= 1 for x in word):
            return tuple(word), tuple(turns)
    raise ValueError("no interior extension")


def offsets(a, turns):
    """Solve the normalized recurrences over the rationals."""
    den = a**len(turns[0])-1
    y = tuple(Fraction(0) for _ in turns[0])
    for row in turns:
        rhs = [t-a*x for t, x in zip(row, y, strict=True)]
        y = tuple(Fraction(v, den) for v in cadence.lift((a,)*len(y), rhs))
        check(all(0 < x < 1 for x in y), "extreme slope")
        yield y


def build(s, d, phases=1):
    """Records of period one or two with the smallest gap for that period."""
    check(s >= 2 and d >= 1 and phases in (1, 2) and d >= phases, "parameters")
    a = 1 << s
    den = a-1
    rows = list(seed.slopes((a,), d))
    turns = [(l[0],)*phases for _, l in rows]
    if phases == 2:
        # Change only the last growth bit. Both resulting slopes are interior.
        scale = den**(d-1)
        r = (a//2*rows[-2][0][0]+scale-1)//scale
        turns[-1] = (2*r, 2*r+1)
    y = list(offsets(a, turns))[-1]
    last, extra = extension(a, y)
    xi = (y[0]+last[0])/2
    turns.append(extra)
    masks = [tuple(l//2 for l in row) for row in turns]
    bits = [tuple(row[i-1]%2 for i in range(phases)) for row in turns]
    zero = (0,)*phases
    records = []
    for j in range(d):
        prev = bits[j-1] if j else zero
        low = masks[j-1] if j else zero
        u = tuple(a*(prev[i]+bits[j][i])+low[i]+masks[j+1][i] for i in range(phases))
        records.append((u, turns[j]))
    controls = (a,)*phases
    residue, gap = list(cadence.prefixes(controls, records))[-1]
    check(gap == den**d * (a+1 if phases == 2 else 1), "gap")
    return controls, bits[:-1], records, (xi.numerator, xi.denominator), residue, gap


def check_pair(s, d, rounds, data, factor=None):
    a, _, records, _, residue, gap = data
    check(rounds > 0 and rounds%len(a) == 0, "rounds")
    if factor is None:
        threshold = (1 << ((s+1)*rounds+s+d+12))*(a[0]**len(a)-1)
        factor = (threshold+gap-1)//gap
    bases = [residue+gap*factor, residue+gap*(factor+1)]
    words, actual = [], []
    for b in bases:
        x = seed.instantiate(data, b)
        events = seed.check_word(b, x, (s,)*rounds)
        period = len(a)*(s+1)
        check(events[:period]*(rounds//len(a)) == events, "phase")
        check(seed.records_from(events[:period], (s,)*len(a), d) == records, "record")
        # Check literal return at each period boundary with unpadded reversal.
        start = seed.value(b, x)
        power = b**d
        head, tail = start//(power*b), start%power
        current, width = start, len(x)
        for i in range(rounds*(s+1)):
            v, rev = current, 0
            while v:
                v, r = divmod(v, b)
                rev = rev*b+r
            current += rev
            width += (i+1)%(s+1) == 0
            if (i+1)%period == 0:
                check((current//b**(width-d), current%power) == (head, tail), "literal ends")
        words.append(x)
        actual.append(events)
    check(actual[0] == actual[1], "different carry tables")
    return bases, words


def exception():
    # The one smaller gap with a changing record. One full turn has three groups.
    records = [((5, 5, 5), (1, 1, 1)), ((11, 4, 5), (2, 2, 3))]
    y = list(offsets(4, [r[1] for r in records]))
    check([lcm(*(v.denominator for v in t)) for t in y] == [3, 21], "resonance")
    check(tuple(21*x for x in y[1]) == (5, 6, 10), "second layer")
    a = (4,)*3
    residue, gap = list(cadence.prefixes(a, records))[-1]
    check((residue, gap) == (8, 21), "exceptional gap")
    return a, [(1, 1, 1), (1, 0, 0)], records, (57879, 65536), residue, gap


def verify():
    cases, digest = 0, sha256()
    for s in range(2, 10):
        for d in (1, 2, 3, 4, 6, 10):
            for phases in range(1, min(2, d)+1):
                data = build(s, d, phases)
                for count in (1, 2, 3, 5):
                    g = count*phases
                    b, x = check_pair(s, d, g, data)
                    digest.update(repr((s, d, g, phases, b, x)).encode()+b"\n")
                    cases += 1
    examples = []
    for s, d, g, data, offset in [(2, 4, 3, build(2, 4), 1), (2, 2, 3, exception(), 3),
                                  (2, 3, 2, build(2, 3, 2), 100), (3, 2, 6, build(3, 2, 2), 100000)]:
        b, x = check_pair(s, d, g, data, offset)
        samples = [list(map(list, row)) for row in data[2]]
        examples.append(dict(ordinary=s, depth=d, rounds=g, gap=b[1]-b[0],
                             bases=b, words=list(map(list, x)), records=samples))
    return dict(pairs=cases, sha256=digest.hexdigest(), examples=examples)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = verify()
    store(REPORT, data, args.write)
    print("Verified", data["pairs"], "pairs and", len(data["examples"]), "explicit examples")
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        inputs = [Path("formal")/(name+".lean") for name in MODULES]
        proof["inputs"] = {str(p): sha256((ROOT/p).read_bytes()).hexdigest() for p in inputs}
        store(LEAN, proof, args.write)
        print("Checked", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
