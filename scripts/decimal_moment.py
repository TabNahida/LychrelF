"""Root density for properties selected by future decimal iterates.

The full-width and shifted third moments share the same opposite sums.
C++ constructs both operators from ordinary carry equations. Python
reconstructs the rows from the separate predecessor automaton and
checks integer certificates. The longer Lean run is optional.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
import lzma
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_nine as nine, decimal_proportion as prior  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ENGINE = prior.ENGINE.with_name("decimal_moment")
REPORT = ROOT/"results/decimal_moment.json"
LEAN = ROOT/"results/decimal_moment_lean.json"
RATIOS = ((170193, 10000), (16246, 1000))
MODULES = tuple(dict.fromkeys(nine.MODULES+prior.MODULES))+tuple("""
    SeparatedCheckpoint MomentSum MomentTensor MomentAligned MomentShift MomentLinked
    MomentArrivals MomentCubes MomentClasses MomentTally MomentStable MomentAggregate
    MomentDensity MomentRate MomentGrowth MomentRows MomentSpec
""".split())
LAST = "MomentNine"
KEYS = ["DecimalMoment."+name for name in """
    merge schedule matching checkpoint at62 compose_guards at200 supply even odd even_rate odd_rate round
    budget finite stable_nine stable_avoid stable_match rare density decomposition
    scale_cost fraction scale_all grouped_positive one_missing estimate_bound joint
    recover tangent bound_slide bound_flat slide_eq flat_eq cubic recurse tensor paid
""".split()]+["Nine.together", "Nine.sync", "Separated.checkpoint", "DecimalShare.exact_nonroots"]


def generated(graphs):
    for i, ratio in enumerate(RATIOS):
        yield from nine.programs(i, graphs[i], ratio=ratio)


def verify(write, folder):
    from scripts import proof_replay as pr
    folder.mkdir(exist_ok=True, parents=True)
    raw = lzma.decompress(nine.ARCHIVE.read_bytes())
    graphs = nine.parse(raw)
    kernel = pr.replay.Kernels(folder)
    sources, programs = {}, {}

    def compile_source(name):
        path = ROOT/"formal"/(name+".lean")
        (folder/path.name).write_bytes(path.read_bytes())
        sources["formal/"+path.name] = pr.replay.digest(path)
        kernel.compile(name)

    for name in MODULES:
        compile_source(name)
    for name, source in generated(graphs):
        path = folder/(name+".lean")
        path.write_text(source)
        programs[path.name] = pr.replay.digest(path)
        kernel.compile(name)
    compile_source(LAST)
    data = pr.verify_export(kernel, LAST, KEYS)
    data.update(inputs=sources, programs=programs, graph_sha256=sha256(raw).hexdigest())
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


UNIT = 2520**2
BOUND = 11*UNIT//4
PRECISION = 10**20


def shifted(s, d):
    return 2*((d+s//2-s%2) % 11)+s//2


def moves(slide):
    """Read the output digits, independently of the C++ input sums."""
    states = {}
    for s in range(4):
        for d in (range(10) if slide else (None,)):
            key = shifted(s, d) if slide else s
            out = [[] for _ in range(19)]
            for a, b in product(range(10), repeat=2):
                t = prior.edge(s, a, d if slide else b)
                if t < 0:
                    continue
                y = shifted(t, b) if slide else t
                if slide:
                    check((y//2+key//2-a-b) % 11 == 0, "residue")
                out[a+b].append(y)
            row = tuple(tuple(sorted(edge)) for edge in out)
            check(states.setdefault(key, row) == row, "different lifts of a quotient state")
    check(len(states) == (22 if slide else 4), "state space")
    return states


def indexed(slide):
    return [s for s in combinations_with_replacement(range(22 if slide else 4), 3)
            if not slide or s[0]//2 == s[-1]//2]


def operator(slide):
    graph = moves(slide)
    inverse = {t: i for i, t in enumerate(indexed(slide))}
    a = []
    for triple in inverse:
        row = [0]*len(inverse)
        for q in range(19):
            m = prior.splits(q, False)
            for s in product(*(graph[i][q] for i in triple)):
                row[inverse[tuple(sorted(s))]] += UNIT//m**2
        a.append(row)
    return a


def mul(a, v):
    return [sum(c*x for c, x in zip(row, v, strict=True)) for row in a]


def positives(a):
    """Check the exact first exponent for which every entry is positive."""
    reach = [{i} for i in range(len(a))]
    for k in range(1, 5):
        reach = [set().union(*(reach[i] for i, c in enumerate(row) if c)) for row in a]
        if all(len(r) == len(a) for r in reach):
            return k
    raise ValueError("fourth power not strictly positive")


def weights(slide):
    if slide:
        return [84, 45, 25, 15, 37, 40, 46, 67, 23, 24, 27, 34, 18, 18, 19, 23,
                17, 16, 16, 18, 18, 16, 16, 17, 23, 19, 18, 18, 34, 27, 24, 23,
                67, 46, 40, 37, 15, 25, 45, 84, 31, 1, 1, 31]
    return [((17 if i in (0, 3) else 9) if i == k else
             (2 if {i, j, k} <= {0, 3} else 1)) for i, j, k in indexed(False)]


def band(a, v):
    check(len(a) == len(v) and min(v) > 0, "test vector must be positive")
    ratios = [(PRECISION*t, UNIT*x) for t, x in zip(mul(a, v), v, strict=True)]
    return min(t//x for t, x in ratios), max((t+x-1)//x for t, x in ratios)


def proof_rows(slide, a, v):
    check(a == operator(slide), "different matrices")
    small = weights(slide)
    check(all(x <= BOUND*y for x, y in zip(mul(a, small), small, strict=True)),
          "integer cubic bound")
    low, high = band(a, v)
    check(high < 273*PRECISION//100 if slide else
          low > 2748*PRECISION//1000 and high-low <= 2, "spectral bracket")
    return dict(dimension=len(v), positive_power=None if slide else positives(a),
                operator_sha256=sha256(json.dumps(a, separators=(",", ":")).encode()).hexdigest(),
                test_vector=v, scaled_lower=None if slide else low, scaled_upper=high,
                small_vector=small)


def matrices(lines):
    report = []
    for slide, n in enumerate((20, 44)):
        check(int(next(lines)) == n, "size")
        rows = [list(map(int, next(lines).split())) for _ in range(n)]
        report.append(proof_rows(bool(slide), [row[1:] for row in rows], [row[0] for row in rows]))
    check(next(lines, None) is None, "extra matrix")
    return report


def literal(pl, s, center):
    """Count arrivals for the leading sum 17, including all interior choices."""
    total, aligned, shifted, both, found = prior.fixed([17, *s], center)
    check(not shifted and not both and found == aligned, "the leading digit cannot be one")
    # For the leading 17: exactly two positive splits and only one aligned step.
    check(total == 2*pl, "family size")
    return found


def test_transfer(a, n, odd):
    """The sum over groups with n inner pairs agrees with the three-path product."""
    t = (2, 2, 2)
    nodes = indexed(False)
    allowed = {0, 2} if odd else {0, 3}
    v = [int(set(s) <= allowed) for s in nodes]
    for _ in range(n):
        v = mul(a, v)
    w = 0
    for qs in product(range(19), repeat=n):
        size = 1
        for q in qs:
            size *= prior.splits(q, False)
        hits = literal(size, qs, "0" if odd else "")
        w += (UNIT**n // (size*size))*hits**3
    check(v[nodes.index(t)] == w, "wrong terminal mass")
    return w


def digits(length):
    odd = length % 2
    check(length >= (45 if odd else 58), "outside the two entry rows")
    a = 60537 if odd else 61547
    e, k = a*length//100000-8, max(1, (a-22000)*length//300000-5)
    check(25*(3*k+6)+11*(length//2-1) <= 25*e, "budget")
    return [length, 13 if odd else 26, e, k]


def graph_check():
    raw = lzma.decompress(nine.ARCHIVE.read_bytes())
    graphs = nine.parse(raw)
    checked = []
    for bit, (p, b) in enumerate(RATIOS):
        nodes = graphs[bit]
        levels = nine.inspect(bit, nodes)
        v = levels[-1]
        slack = [b*x-p*y for x, y in zip(nine.multiply(nodes, v), v, strict=True)]
        check(min(slack) >= 0, "weaker growth at a vertex")
        c = 9*nine.outer_weight(bit)*v[0]
        h, f, a = (1925, 13, 60537) if bit else (2770, 26, 61547)
        check(c**100 >= f**100*10**h and p**50000 >= b**50000*10**a, "power comparison")
        checked.append(dict(parity=bit, multiplier=[p, b], vertices=len(v),
                            min_slack=min(slack), first=16+bit+2*nine.PARAMS[bit][0]))
    return dict(sha256=sha256(raw).hexdigest(), comparisons=checked)


def report():
    raw = subprocess.run([ENGINE], capture_output=True, text=True, check=True).stdout
    operators = matrices(iter(raw.splitlines()))
    a = operator(False)
    return dict(unit=UNIT, precision=PRECISION, operators=operators,
                leading_17_scaled=[[n, test_transfer(a, n, False), test_transfer(a, n, True)]
                                   for n in range(4)],
                graphs=graph_check(), fields=["digits", "coefficient_in_tenths", "exponent",
                                              "exception_exponent"],
                entries=[digits(i) for i in (45, 58, 99, 100, 1000, 1001,
                                             25662450, 25662451, 41388550, 41388551)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    data = report()
    store(REPORT, data, args.write)
    print("Checked both cubic operators, the leading-17 controls and the two growth rates.",
          flush=True)
    if args.lean:
        with TemporaryDirectory() as d:
            verify(args.write, Path(d))


if __name__ == "__main__":
    main()
