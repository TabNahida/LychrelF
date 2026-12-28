"""Minimum middle for five repetitions of the neutral twelve-step exterior.

Run an open block test and independently enumerate its time words from
the outside in. Complete the surviving prefixes at two different cuts.
Check each finite hit again by literal integer arithmetic. The long runs
can be resumed for verification with --read, without repeating the search.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_caps as cap  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

fixed, neutral, dl = cap.fixed, cap.neutral, cap.dl
REPORT = ROOT/"results/decimal_fifth.json"
DEPTHS = (8, 9)


def count_file(path, depth):
    """Read the sorted base-19 ids without constructing giant lists of integers."""
    counts = []
    with path.open("rb") as src:
        for i, line in enumerate(src):
            check(line.endswith(b"\n"), "short filter row")
            tag, size, rest = line.split(b" ", 2)
            check(int(tag) == i < 12 and int(size) > 0, "phase")
            last, count = -1, 0
            for word in rest.split():
                value = int(word)
                check(last < value < 19**depth, "prefix order or depth")
                count += 1
                last = value
            check(int(size) == count, "prefix count")
            counts.append(count)
    check(len(counts) == 12, "missing phase")
    return counts


def phases():
    rows, _ = cap.neutral_graph()
    return fixed.inputs(rows, [])[0]


def summary(records, frames):
    """Count the realizations and recover all three relevant gap widths."""
    cases = set()
    for m, i, code, r in records:
        check(m == 25 and r == 5, "threshold changed")
        q, c = fixed.decode(code, m)
        check((i, q, c) not in cases, "duplicate")
        cases.add((i, q, c))
    check(cases, "missing witnesses")
    return neutral.profile(frames, 12, 5, 25, sorted(cases))


def verify(folder, read=False, cuda=False):
    folder.mkdir(exist_ok=True, parents=True)
    source = folder/"phases.txt"
    text = phases()
    if not read:
        source.write_text(text)
    check(source.read_text() == text, "exterior rows")
    frames, data = dl.exterior(12)
    dl.boundary(12)
    check(data["escape_steps"] < 24, "exceptional last pair")
    frames = [list(frames[i]) for i in range(12)]
    if not read:
        dl.db.run("decimal_gate", max(DEPTHS), 5, folder/"prefix", source=source)
    reports, searches = [], []
    engine = "cuda_fixed" if cuda else "decimal_fixed"
    for k in DEPTHS:
        first = folder/f"prefix{k}"
        second = folder/f"audit{k}"
        result = folder/f"search{k}"
        if not read:
            dl.db.run("audit_decimal_gate", k, 5, source=source, output=second)
        check(dl.db.digest(first) == dl.db.digest(second), "different open filters")
        counts = count_file(first, k)
        if not read:
            dl.db.run(engine, 23, 25, 5, k, first, source=source, output=result)
        hits, tables = fixed.collect(result, set(range(12)), 23, 25, 5, k, sum(counts))
        trials = [sum(counts)*19**(m//2-k)*(10 if m%2 else 1) for m in range(23, 26)]
        # The two open filters reject different numbers of short-lived
        # middles. Only the hits at or above five rounds must coincide.
        reports.append(dict(depth=k, prefixes=counts, filter=dl.db.digest(first),
                            trials=trials, survivors={str(m):row for m, row in tables.items()}))
        searches.append(sorted(hits))
        print(k, sum(counts), trials, len(hits), flush=True)
    check(searches[0] == searches[1], "different five-round profiles")
    entry = summary(searches[0], frames)
    return dict(filters=reports, frames={"12":frames}, minima=[entry])


def programs(data):
    files, keys = neutral.programs(data)
    return {"DecimalFifth":files["DecimalNeutral"]}, keys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--read", type=Path)
    group.add_argument("--keep", type=Path)
    parser.add_argument("--cuda", action="store_true", help="complete prefixes on a CUDA device")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = verify(args.read or args.keep or Path(tmp), bool(args.read), args.cuda)
    store(REPORT, report, args.write)
    if args.lean:
        neutral.batch.replay("decimal_fifth", "DecimalOrbitFrames", *programs(report), args.write)


if __name__ == "__main__":
    main()
