#!/usr/bin/env python3
"""Check first positive hits on reverse-and-add paths to A, including the long-delay family."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402
from scripts import verify_short_ancestors as inverse  # noqa: E402
from scripts import verify_power_ancestors as arithmetic  # noqa: E402

REPORT = ROOT/"results/entrance_times.json"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def forward(b, n, depth):
    """The ordinary integer path, continuing through all palindromes."""
    target = arithmetic.goal(b)
    hits = []
    for t in range(depth+1):
        ds = arithmetic.digits(b, n)
        if ds == ds[::-1]:
            hits.append(t)
        if t == depth:
            check(n == target, "wrong arrival")
        else:
            check(n < target, "early arrival or overshoot")
            n += arithmetic.number(b, ds[::-1])
    return hits


def passes(b, row):
    w, x, y, z = row
    check(w == 6, "six-digit condition")
    d = b//2
    return y == b-1 or y == 3*d+1 or (2*x == d and y == 3*x and z == 5*x)


def verify_row(b, row, depth, hit):
    w, x, y, z = row
    check(3 <= w <= 6 and 1 <= depth and 0 <= hit < depth, "row timing")
    n = inverse.materialize(b, row, [lo for lo, _ in inverse.split_bounds(b, row)])
    times = forward(b, n, depth)
    check(hit == next((t for t in times if t), 0), "first positive palindrome")
    if w == 6:
        expected = 0 if passes(b, row) else 1 if max(x, y, z) < b else 2
    elif w == 5:
        expected = hit if b % 2 else 0
    elif w == 4:
        expected = int(x == b//2)
    else:
        expected = int(x == b-1 or b == 3)
    check(hit == expected and hit <= (b-1).bit_length()+3, "positive-step formula")
    return n


def verify(text, lo, hi, summary):
    lines = iter(text.splitlines())
    check(next(lines, "") == f"B {lo} {hi} {3 if summary else 2}", "time header")
    found, histogram, records = {}, {}, []
    last = Counter()
    for line in lines:
        tag, *raw = line.split()
        if tag == "E":
            counts = tuple(map(int, raw))
            check(len(counts) == 6 and next(lines, None) is None, "time totals")
            break
        if tag == "T" and summary:
            w, first, count = map(int, raw)
            check(3 <= w <= 6 and 0 <= first <= last[w] and count > 0, "time range")
            check(first not in histogram.setdefault(w, {}), "duplicate histogram entry")
            histogram[w][first] = count
            continue
        check(tag == "H" and len(raw) == 7, "unknown time row")
        b, w, depth, x, y, z, first = map(int, raw)
        key = w, x, y, z
        check(lo <= b <= hi and (b, key) not in found, "duplicate or out of bounds")
        n = verify_row(b, key, depth, first)
        found[b, key] = (depth, first)
        if summary:
            check(first > last[w], "nonrecord delay")
            last[w] = first
            records.append(dict(base=b, row=list(key), first=first, depth=depth, example=n))
        else:
            hist = histogram.setdefault(w, Counter())
            hist[first] += 1
    else:
        raise ValueError("missing timing totals")
    check([sum(histogram.get(w, {}).values()) for w in range(1, 7)] == list(counts), "totals mismatch")
    digest = sha256(text.encode()).hexdigest()
    if summary:
        for w, entries in histogram.items():
            check(max(entries) == last[w], "missing maximum")
        return dict(through=hi, rows_by_width=counts, first_by_width=histogram, records=records,
                    native_sha256=digest)
    check(lo == hi, "one control base expected")
    b = lo
    shapes = {key: depth for (_, key), (depth, _) in found.items()}
    six = {key: d for key, d in shapes.items() if key[0] == 6}
    short = {key: d for key, d in shapes.items() if key[0] < 5}
    check(six == inverse.six_rows(b) and short == inverse.short_rows(b), "missing input class")
    if b % 2 == 0:
        check(shapes == arithmetic.classes(b), "even classes")
    clear, strict, total, failure = Counter(), Counter(), Counter(), Counter()
    for (_, key), (_, hit) in found.items():
        w = key[0]
        count = inverse.mass(b, key)
        total[w] += count
        if hit:
            failure[hit] += count
            continue
        clear[w] += count
        # There is exactly one palindromic splitting iff all pair sums are even.
        strict[w] += count-int(all(x % 2 == 0 for x in key[1:]))
    if short:
        d = b//2
        check(clear[3]+clear[4] == 3*d+2-int(b == 3) and strict[3]+strict[4] == 3*d,
              "short classification by convention")
    if b <= 9:
        ground = arithmetic.direct(b)
        literal = Counter()
        for n, depth in ground.items():
            if depth:
                literal[next((t for t in forward(b, n, depth) if t), 0)] += 1
        check(literal[0] == sum(clear.values()) and sum(literal.values()) == sum(total.values()),
              "literal clearance")
        literal.pop(0, None)
        check(literal == failure, "literal time counts")
    return dict(base=b, classes=len(shapes), first_hits=dict(failure), native_sha256=digest,
                inputs=[total[w] for w in range(3, 7)], clear_positive=[clear[w] for w in range(3, 7)],
                clear_strict=[strict[w] for w in range(3, 7)])


def delays(k, text=None):
    """Realize every time from one to 2(k+1) in the same base."""
    h = 1 << k
    b = (2*h-1)*(8*h*h+1)
    check(2**(3*k+3) < b < 2**(3*k+4), "family base")
    n = arithmetic.number(b, [1, b+1-8*h, 8*h-3, b-1, 0])
    depth, first = 4*k+6, 2*k+2
    check(forward(b, n, depth) == [first, 3*k+3], "two-hit profile")
    x = n
    for i in range(first):
        ds = arithmetic.digits(b, x)
        check(len(ds) == 5 and ds != ds[::-1], "shifted input")
        check(first-i+2*k+4 == depth-i, "shifted depth")
        if text is not None:
            key = (5, ds[0]+ds[4], ds[1]+ds[3], 2*ds[2])
            check(text.get(key) == (depth-i, first-i), "missing shifted witness")
        x += arithmetic.number(b, ds[::-1])
    return dict(k=k, base=b, example=n, first=first, second=3*k+3, arrival=depth,
                inverse_checked=text is not None)


def run(bin_dir=None):
    with executable("short_ancestors", bin_dir=bin_dir) as exe:
        def query(lo, hi, mode):
            return subprocess.check_output([exe], input=f"{lo} {hi} {mode}\n", text=True)
        summary = verify(query(2, inverse.LIMIT, 3), 2, inverse.LIMIT, True)
        totals = json.loads(inverse.REPORT.read_text())["census"]["class_totals_by_width"]
        check(totals == list(summary["rows_by_width"]), "independent census mode")
        controls = []
        for b in inverse.BASES:
            controls.append(verify(query(b, b, 2), b, b, False))
        family = []
        for k in (*range(19), 24, 32, 48, 64, 100):
            h = 1 << k
            b = (2*h-1)*(8*h*h+1)
            rows = None
            if b <= 1 << 60:
                text = query(b, b, 2)
                verify(text, b, b, False)
                rows = {}
                for line in text.splitlines()[1:-1]:
                    _, w, depth, x, y, z, first = map(int, line.split()[1:])
                    rows[w, x, y, z] = depth, first
            family.append(delays(k, rows))
    sources = [Path(__file__).resolve(), ROOT/"scripts/short_ancestors.cpp",
               ROOT/"scripts/verify_power_ancestors.py", ROOT/"scripts/verify_short_ancestors.py",
               ROOT/"scripts/native.py"]
    return dict(census=summary, controls=controls, delayed=family,
                sources={f.name: sha256(f.read_bytes()).hexdigest() for f in sources},
                scope="Paths to A excluding A as input. Zero in first_by_width means no positive "
                      "hit through A. A clear prefix gives no conclusion about A's future.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    result = run(args.bin_dir)
    raw = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if args.write:
        REPORT.write_text(raw)
    check(REPORT.read_text() == raw, "incoming times report differs")
    print("Checked", sum(result["census"]["rows_by_width"]), "incoming classes,",
          len(result["controls"]), "full controls and", len(result["delayed"]), "delay families")


if __name__ == "__main__":
    main()
