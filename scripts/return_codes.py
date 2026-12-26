"""Check two interchangeable closed walks and generate Lychrel numbers.

The local checks use only the four labelled paths. The optional graph
census requires the C++ program, but is not used to prove their validity.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import chain, permutations, product
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import (TARGETS, certify, check, chunks, read_chunks,  # noqa: E402
                                  step, store)

REPORT = ROOT / "results/return_codes.json"
GRAPHS = ROOT / "results/return_graphs.json"
BASES = {b: w for b, w, _ in TARGETS if b not in (21387, 95660)}
UNIQUE = 15718074
LIMIT = 95000000
LABELS = "PABS"


def next_cuts(b, schedule, before, pair):
    """Try the two possible incoming high carries in every column.

    At a growing row the high entry of a cut is the *deferred sum*
    (in [-1,b-1]). At an ordinary row it is the outgoing high carry.
    None designates the exterior of a positive word.
    """
    a, z = pair
    root = before is None
    if root:
        before = ((0, 0),)*len(schedule)
    if a-before[-1][1] not in (0, 1) or (root and a != 1):
        return

    def extend(i, q):
        if i == len(schedule):
            if q == a+z:
                yield ()
            return
        c, h = before[i]
        C, x = divmod(q+c, b)
        if i == len(schedule)-1 and x != z:
            return
        for H in (0, 1):
            if schedule[i] == "0":
                y, entry = q+H-b*h, H
            else:
                y, entry = h+H, q-b*H
                if not -1 <= entry < b or (root and not H):
                    continue
            if not int(root) <= y < b or (i == len(schedule)-1 and y != a):
                continue
            for suffix in extend(i+1, x+y):
                yield ((C, entry),)+suffix

    yield from extend(0, a+z)


def possible_schedules(b, first, p, growth):
    """Before reading any inner digits, propagate only the outermost sum."""
    start = sum(first)
    out = set()

    def visit(q, word):
        if len(word) == p:
            if q == start and word.count("1") == growth:
                out.add(word)
            return
        if q >= b-1:
            visit(1+q % b, word+"1")
        for H in (0, 1):
            if q+H < b:
                visit(2*q+H, word+"0")

    visit(start, "")
    return out


def stable(b, w, d):
    cut = []
    e = d
    for bit in w:
        c = int(2*e >= b)
        e = (2*e) % (b-1)
        check(0 < e < b-1, "degenerate middle")
        cut.append((c, c if bit == "0" else e-c))
    check(e == d, "middle failed to return")
    return tuple(cut)


def assemble(paths, code, d, padding=0):
    """Read high/low pairs from outside to inside. A zero means path A."""
    check(set(code) <= {"0", "1"} and padding >= 0, "binary string and nonnegative padding required")
    pairs = tuple(chain(paths["P"], *(paths["AB"[int(t)]] for t in code), paths["S"]))
    return tuple(a for a, _ in pairs)+(d,)*padding+tuple(z for _, z in reversed(pairs))


def fixed_length(paths, code, d, padding=0):
    """Each bit occupies twice the longer loop length. Pad only at the centre."""
    a, z = len(paths["A"]), len(paths["B"])
    check(a <= z and padding >= 0, "loop order or padding")
    return assemble(paths, code, d, padding+2*(z-a)*code.count("0"))


def count(width, start, left, right, growth):
    """One class per code and available growth residue. Costs are in digits."""
    check(min(start, left, right, growth) > 0, "all lengths must be positive")
    if width < start:
        return 0
    # Only the last max(left,right) entries are needed.
    ring = [0] * (max(left, right) + 1)
    for n in range(width - start + 1):
        value = min(growth, n + 1)
        for size in (left, right):
            if size <= n:
                value += ring[(n - size) % len(ring)]
        ring[n % len(ring)] = value
    return value


def census(row, width):
    args = width, row["initial_width"], 2*row["pairs"]["A"], 2*row["pairs"]["B"]
    return dict(width=width, codes=count(*args, 1),
                merge_classes=count(*args, row["schedule"].count("1")))


def return_test(b, p, g, word):
    """Full finite predicate, allowing any middle digits and growth order."""
    if not word or not word[0]:
        return False
    w = len(word)//2
    y = word
    for _ in range(p):
        y = step(b, y)
    return len(y) == len(word)+g and y[:w] == word[:w] and (not w or y[-w:] == word[-w:])


def minor(b, w, d, paths, bits, padding=0):
    """Build a literal middle unfolding on a small selected set of rows and columns."""
    words = [fixed_length(paths, "".join(x), d, padding) for x in product("01", repeat=bits)]
    n = len(words[0])
    check(all(len(x) == n for x in words), "unequal lengths")
    for i, x in enumerate(words):
        for j, y in enumerate(words):
            mixed = x[:n//2]+y[n//2:]
            check(return_test(b, len(w), w.count("1"), mixed) == (i == j), "minor")
    return len(words)


def check_paths(b, w, d, paths):
    P, A, B, S = (paths[k] for k in LABELS)
    g = w.count("1")
    check(w[-1] == "1" and all(paths.values()) and len(A) <= len(B), "empty or unordered")
    check(all(0 <= t < b for v in paths.values() for pair in v for t in pair), "digits")
    check(possible_schedules(b, P[0], len(w), g) == {w}, "other growth schedule possible")

    def walk(states, path):
        for pair in path:
            states = {s for cut in states for s in next_cuts(b, w, cut, pair)}
        return states

    joint = walk({None}, P)
    check(len(joint) == 1, "prefix ambiguity")
    boundary = next(iter(joint))
    stops = []
    for X, Y in ((A, B), (B, A)):
        check(walk(joint, X) == joint, "loop is not closed")
        check(X[0][0] != Y[0][0] and X[0][1] != Y[0][1], "indistinct first digits")
        check(not list(next_cuts(b, w, boundary, (X[0][0], Y[0][1]))), "mixed first pair")
        j = next((i for i, (x, s) in enumerate(zip(X, S)) if x != s), None)
        check(j is not None, "suffix and loop are prefix comparable")
        stops.append(j)
    end = stable(b, w, d)
    check(end in walk(joint, S), "suffix cannot reach the middle")
    check(end in next_cuts(b, w, end, (d, d)), "unstable middle")
    # Include the end marker S. Thus even when one binary word is a proper
    # prefix of another, splicing opposite halves is rejected before padding.
    failures = {}
    for a, z in permutations("ABS", 2):
        states = joint
        for j, (x, y) in enumerate(zip(paths[a], paths[z])):
            states = walk(states, [(x[0], y[1])])
            if not states:
                failures[a + z] = j
                break
        check(not states, "mixed labels survive to the end of a block")

    # Independently recover phase digits by ordinary addition. The first
    # mismatch must be in the common part, away from the two variable loops.
    samples = {}
    for code in ("", "0", "1", "01", "10"):
        row, phases = certify(b, w, d, assemble(paths, code, d))
        check(max(row["mismatch"]) < len(P), "mismatch outside common prefix")
        profile = [(x[:len(P)], x[-len(P):], e) for x, e in phases]
        if not code:
            common = profile
            mismatch = row["mismatch"]
        check(profile == common, "prefix varies with code")
        samples[code] = row["seed_sha256"]
    exclude = []
    for i, (hi, lo, e) in enumerate(common[1:], 1):
        if w[i:]+w[:i] == w and e == d:
            j = next((r for r in range(len(P)) if (hi[r], lo[-1-r]) != P[r]), None)
            check(j is not None, "unresolved phase offset")
            exclude.append([i, j])
    result = dict(base=b, schedule=w, inserted_digit=d, pairs={k: len(paths[k]) for k in LABELS},
                initial_width=2*(len(P)+len(S)), digits_per_bit=2*len(B),
                joint=[list(row) for row in boundary], suffix_mismatch=stops,
                mixed_rejection=failures,
                palindrome_mismatch=mismatch, shift_mismatch=exclude, samples=samples,
                identity_minor=[minor(b, w, d, paths, 2, k) for k in (0, 1)],
                blocks={k: chunks(tuple(chain.from_iterable(paths[k]))) for k in LABELS})
    result["census"] = [census(result, x) for x in (result["initial_width"], 1000, 2000, 5000)]
    return result


def decode(row):
    result = {}
    for k in LABELS:
        seq = read_chunks(row["blocks"][k])
        check(len(seq) % 2 == 0, "unpaired digits")
        result[k] = tuple(zip(seq[::2], seq[1::2]))
    return result


def parse(b, text):
    lines = text.splitlines()
    check(len(lines) == (1 if b == UNIQUE else 6) and lines[0].startswith("G "), "graph protocol")
    cuts, edges, collisions, shortest, *digits = map(int, lines[0].split()[1:])
    graph = dict(base=b, schedule=BASES[b], cuts=cuts, edges=edges,
                 label_collisions=collisions, shortest=shortest, terminal_digits=sorted(digits))
    if b == UNIQUE:
        check(len(digits) == 1 and cuts == shortest == edges-1, "unique path count")
        return graph, None
    tag, index, digit = lines[1].split()
    check(tag == "C" and 1 <= int(index) <= cuts and int(digit) in digits, "branch index")
    graph["branch"] = int(index)
    blocks = {}
    for k, line in zip(LABELS, lines[2:]):
        tag, *ds = line.split()
        check(tag == k, "block order")
        blocks[k] = chunks(ds)
    return graph, check_paths(b, BASES[b], int(digit), decode(dict(blocks=blocks)))


def graph_scan(binary, b):
    def invoke(mode):
        return subprocess.check_output([binary, mode, str(b), BASES[b], str(LIMIT)], text=True)
    text = invoke("interval")
    check(text == invoke("packed"), f"graph mismatch in base {b}")
    return parse(b, text)


def verify():
    rows = json.loads(REPORT.read_bytes())
    check([r["base"] for r in rows] == [b for b in BASES if b != UNIQUE], "base list")
    actual = [check_paths(r["base"], BASES[r["base"]], r["inserted_digit"], decode(r)) for r in rows]
    store(REPORT, actual, False)
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true", help="also rebuild the full useful graphs")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--base", type=int, choices=[b for b in BASES if b != UNIQUE])
    parser.add_argument("--bits", default="", help="binary string, default empty")
    parser.add_argument("--pad", type=int, default=0, help="additional central digits")
    parser.add_argument("--raw", action="store_true", help="omit automatic equal-length padding")
    parser.add_argument("--width", type=int, help="count all represented classes at this width")
    args = parser.parse_args()
    if args.jobs < 1 or args.write and not args.scan:
        parser.error("--jobs must be positive, --write requires --scan")
    if args.pad < 0 or set(args.bits)-{"0", "1"} or (args.bits or args.pad or args.raw) and not args.base:
        parser.error("give --base with binary --bits and nonnegative --pad")
    if args.width is not None and (args.width < 1 or args.bits or args.pad or args.raw):
        parser.error("--width requires a positive length and no word options")
    if args.scan:
        with ThreadPoolExecutor(args.jobs) as pool:
            data = list(pool.map(lambda b: graph_scan(args.bin_dir/"return_codes", b), BASES))
        store(GRAPHS, [g for g, _ in data], args.write)
        store(REPORT, [r for _, r in data if r], args.write)
    rows = verify()
    if args.width is not None:
        for row in rows:
            if not args.base or args.base == row["base"]:
                print(json.dumps(dict(base=row["base"], **census(row, args.width))))
    elif args.base:
        row = next(r for r in rows if r["base"] == args.base)
        generate = assemble if args.raw else fixed_length
        digits = generate(decode(row), args.bits, row["inserted_digit"], args.pad)
        print(",".join(map(str, digits)))
    else:
        for r in rows:
            print(f"Base {r['base']}: 2^m disjoint trajectories at length "
                  f"{r['initial_width']} + {r['digits_per_bit']}m + k for every k >= 0")


if __name__ == "__main__":
    main()
