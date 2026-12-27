"""Affine certificates in power-of-two bases and exact two-round counts."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import power_cuts, proof_replay, slow_graph as graph  # noqa: E402
from scripts.return_seeds import check, step, store  # noqa: E402

REPORT = ROOT/"results/slow_returns.json"
LEAN = ROOT/"results/slow_returns_lean.json"
MODULES = (*power_cuts.MODULES[:power_cuts.MODULES.index("CutDecode")+1],
           "MiddleDigits", "PowerRoots", "ShiftEdge", "ShiftGraph", "ShiftClock", "RunShell",
           "SlowClock", "SlowRound", "SlowEdge", "SlowPad", "SlowPath", "SlowValue",
           "SlowCertificate", "SlowStay", "SlowMeeting")
KEYS = ["Slow."+key for key in ("grow", "split", "Round.codes", "Round.atStep", "connect",
        "finish", "removeLayer", "lift", "walk", "Match.size", "Match.zeros", "View.formula",
        "run", "certificate", "Test.strict", "Test.phase", "Test.stay", "Test.disjoint",
        "Test.meeting")]
JOBS = [(r, 30//r, 12) for r in range(1, 7)]
SIZES = (7, 14, 30, 50, 100, 200, 1000)


def series(binary, edges, stops):
    # Coefficients indexed by the full length, not just the interior.
    num = {7: 1, 15: 1, 16: -1}
    den = {0: 1, 1: -1, 7: -1, 9: -1, 10: 1, 14: -1, 16: 1}
    if binary:
        num.update({9: 1, 12: 1, 15: 2})
        den.update({11: -1, 14: -2, 17: -1})
    # Beyond the numerator the residual sequence is a fixed linear functional
    # of powers of one adjacency matrix. Its dimension bounds the zero test.
    through = max(max(num)+1, max(den)+4)+len(edges)-1
    counts = graph.counts(edges, stops, max(through, max(SIZES)))
    for i in range(through+1):
        check(sum(a*counts[i-j] for j, a in den.items() if j <= i) == num.get(i, 0),
              "incorrect generating function")
    return dict(numerator=sorted(num.items()), denominator=sorted(den.items()),
                verified_through=through, counts=[counts[i] for i in SIZES],
                new_orbits=[counts[i]-counts[i-1] for i in SIZES])


def sample(r, x, rounds):
    for _ in range(rounds*(r+1)):
        x = step(1 << r, x)
    return x


def pad(b, x, h):
    return x[:2]+(b-1,)*h+x[2:-2]+(0,)*h+x[-2:]


def numeric(b, x):
    v = 0
    for digit in x:
        v = b*v+digit
    return v


def table(b, data):
    states, edges, stops = data
    check(edges[0] == [0, 1] and states[1][1] == b-1 and 0 not in stops, "root split")
    r = b.bit_length()-1
    return dict(vertices=states, successors=edges, terminal=stops,
                series=series(r == 1, edges, stops))


def generate(r, width, data):
    """Enumerate by path. A path selects each high digit, then the facing low digit."""
    b = 1 << r
    states, edges, stops = data
    base = states[0][0]+1
    check(base == b or base == 4 and b > 4, "wrong graph")
    if b != base:
        states = [graph.lift(x, b) for x in states]
    for path in graph.paths(edges, stops, width):
        yield graph.encode(states, path)


def expected(job, template):
    r, hi, max_h = job
    b = 1 << r
    words, rows = [], []
    for d in range(4, hi+1):
        by_width = set()
        top = min(max_h, (62//r-d)//2)
        for x in generate(r, d, template):
            z = sample(r, x, 2)
            check(len(x) == d and z == pad(b, x, 1), "incorrect path")
            value = numeric(b, x)
            check(numeric(b, z) == b*value+(b*b-1)*b**(d-1), "affine target")
            by_width.add(value)
        check(len(by_width) == graph.counts(*template[1:], d)[-1], "collision")
        rows.append([r, d, top, b**d-b**(d-1), len(by_width)])
        words.extend(f"W {r} {d} 1 {v}\n" for v in sorted(by_width))
        words.append("D "+" ".join(str(a) for a in rows[-1][:-1])+"\n")
    return "".join(words), rows


def survey(binary=None, workers=1):
    tiny, general = graph.concrete(2), graph.concrete(4)
    dead = graph.universal(*general)
    for r in (3, 4, 5, 6, 7):
        a, b, c = graph.concrete(1 << r)
        check(([graph.lift(x, 1 << r) for x in general[0]], *general[1:]) == (a, b, c),
              "graph specialization")

    def check_one(job):
        text, rows = expected(job, tiny if job[0] == 1 else general)
        if binary:
            search = subprocess.check_output([binary], input=" ".join(map(str, job))+"\n",
                                             text=True)
            check(search == text, f"direct iteration, exponent {job[0]}")
        return text, rows

    digest, work = sha256(), []
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for text, rows in pool.map(check_one, JOBS):
            digest.update(text.encode())
            work.extend(rows)
    return dict(widths=SIZES, binary=table(2, tiny), other=table(4, general),
                image_columns=["states", "edges", "accepting"], excursions=dead,
                work_columns=["exponent", "width", "last_multiplier", "tested", "hits"],
                work=work, inputs=sum(a[3] for a in work), hits=sum(a[4] for a in work),
                first_hits_sha256=digest.hexdigest())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--workers", type=int, choices=range(1, 7), default=1)
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.write and not (args.lean or args.search):
        ap.error("--write requires --lean or --search")
    report = survey(args.native/"slow_returns" if args.search else None, args.workers)
    store(REPORT, report, args.search and args.write)
    print("Verified both graphs and", report["hits"], "hits", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            replay = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, replay, args.write)
        print("Replayed", replay["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
