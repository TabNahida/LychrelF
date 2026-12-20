#!/usr/bin/env python3
"""Verify complete carry charts, their trim and their block languages."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PATS = ["50", "10", "1510", "4000", "200", "100", "2000", "100"]


def check(ok, error):
    if not ok:
        raise ValueError(error)


def arcs(word, state, digit):
    # Work across time by layers. Read the base-64 boundary least digit first.
    front = [(0, 2*digit)]
    for i, symbol in enumerate(word):
        state, data = divmod(state, 64)
        y, bits = divmod(data, 4)
        answer = []
        for prefix, total in front:
            c, low = divmod(total + (bits & 1), 10)
            for incoming in range(2):
                h, high = divmod(total + incoming, 10)
                if h != bits//2:
                    continue
                right = y if symbol >= 2 else high
                if symbol % 2 and right != low:
                    continue
                box = 4*high if symbol >= 2 else 0
                answer.append((prefix + 64**i * (box + 2*incoming + c), right + low))
        front = answer
    check(not state, "overflow")
    return sorted(b for b, _ in front)


def brackets(xs):
    return "["+",".join(map(str, xs))+"]"


def validate(lines):
    stats, code = [], ["import MidLanguage", "", "/-! Complete reachable sets and projections. -/",
                       "namespace FourPhase.Middle", "set_option maxRecDepth 18000",
                       "set_option maxHeartbeats 96000000", ""]
    for i, expected in enumerate(PATS, 1):
        visit, growth, pat, num = next(lines).split()
        check(pat == expected and len(visit) == len(growth) <= 10, "header")
        symbols = [int(h)+2*int(g) for h, g in zip(visit, growth)]
        check(all(0 <= d < 4 for d in symbols), "schedule")
        start = sum(int(d)*6*64**j for j, d in enumerate(growth))
        tags, graph = {}, {}
        for _ in range(int(num)):
            state, tag, *edges = next(lines).split()
            s = int(state)
            check(s not in tags, "duplicate")
            tags[s] = int(tag)
            graph[s] = [tuple(map(int, a.split(":"))) for a in edges]
        w = len(pat)
        check(tags[start] == 0 and tags[0] == w, "boundaries")
        live = {0}
        seen = {start}
        for s, edges in graph.items():
            check(sorted(edges) == [(d, b) for d in range(10) for b in arcs(symbols, s, d)], "arcs")
            check(all(b in tags for d, b in edges), "closure")
        for _ in tags:
            live |= {a for a, edges in graph.items() if any(b in live for _, b in edges)}
            seen |= {b for a in seen for _, b in graph[a]}
        check(seen == set(tags), "reachability")
        check(live == {a for a in tags if tags[a] <= w}, "trim")
        for s in live:
            k = tags[s]
            letter = int((pat+"0")[k])
            want = {k+1} if k+1 < w else {0, w}
            check({(d, tags[b]) for d, b in graph[s] if b in live}
                  == {(letter, u) for u in want}, "quotient")
            if k == w:
                check((0, 0) in graph[s], "termination")
        stats.append(dict(word=symbols, pattern=pat, reachable=len(tags), live=len(live),
                          edges=sum(map(len, graph.values())),
                          live_edges=sum(b in live for a in live for _, b in graph[a])))
        code += [f"def key{i} : Nat → Nat"]
        code += [f"  | {s} => {t}" for s, t in tags.items() if s in live]
        code += ["  | _ => 99", "", f"def chart{i} : Chart :=", "  ⟨"+brackets(symbols)+", "+
                 brackets(pat)+",", "   ["+",\n    ".join(",".join(map(str, list(tags)[j:j+4]))
                 for j in range(0, len(tags), 4))+f"], key{i}⟩", "",
                 f"theorem valid{i} : chart{i}.Cert := by decide +kernel", ""]
    check(not list(lines), "tail")
    code += [f"#print axioms FourPhase.Middle.valid{i}" for i in range(1, 9)]
    code += ["end FourPhase.Middle"]
    return stats, ("\n".join(code)+"\n").encode()


def native(cxx):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)/"charts"
        flags = (["-O3"] if cxx == "g++" else
                 ["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all"])
        subprocess.run([cxx, "-std=c++20", "-Wall", "-Wextra", "-Werror", *flags,
                        ROOT/"charts.cpp", "-o", path], check=True)
        return subprocess.check_output([path])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--write", action="store_true")
    g.add_argument("--saved", action="store_true")
    args = p.parse_args()
    path = ROOT/"charts.txt"
    if args.saved:
        raw = path.read_bytes()
    else:
        raw = native("g++")
        check(native("clang++") == raw, "compiler disagreement")
    stats, table = validate(iter(raw.decode().splitlines()))
    negatives = []
    for orig, replacement, reason in [(b"6 0 5:1", b"6 0 4:1", "arcs"),
                                      (b"1 1 0:0", b"1 2 0:0", "quotient")]:
        test = raw.replace(orig, replacement, 1)
        try:
            validate(iter(test.decode().splitlines()))
        except ValueError as e:
            check(str(e) == reason, "wrong rejection")
            negatives.append(str(e))
        else:
            raise ValueError("damaged graph accepted")
    lean = ROOT/"MidCharts.lean"
    if args.write:
        lean.write_bytes(table)
        path.write_bytes(raw)
    check(path.read_bytes() == raw and lean.read_bytes() == table, "code or data")
    report = dict(charts=stats, rejected=negatives, sha256={x.name: sha256(x.read_bytes()).hexdigest()
                    for x in (path, lean, ROOT/"charts.cpp", Path(__file__))})
    log = ROOT/"charts.json"
    if args.write:
        log.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    check(json.loads(log.read_bytes()) == report, "report")
    print("Verified eight finite projections and regenerated MidCharts.lean")


if __name__ == "__main__":
    main()
