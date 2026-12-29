"""Reproduce or replay seven twelve-step comparisons at depth at least 71.

Without an option, replay all positive profiles with ordinary integers.
--keep performs the exhaustive search. --read checks retained counts and
filters, with --audit to regenerate each independently checked prefix list.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_caps as c  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_seven.json"
PROFILES = ROOT/"results/decimal_seven.txt"
ROUNDS, DEPTH = 7, 11


def neutral_phase(graph, phase):
    """Only the chosen phase of the recurrent node can start a path."""
    lines = graph.splitlines(keepends=True)
    check(0 <= phase < 12 and lines[0] == "24\n" and len(lines) == 73, "neutral graph")
    for i in range(12):
        if i != phase:
            lines[2+3*i] = lines[3+3*i] = "0\n"
    return "".join(lines)


def partitions(folder, inputs, read):
    """Keep the twelve neutral phases separate to bound peak memory."""
    for typ, (entries, graph, labels) in inputs.items():
        if typ == "nine":
            yield typ, entries, graph, labels
            continue
        check(typ == "neutral" and labels == set(range(12)), "phase labels")
        for i in sorted(labels):
            name = f"neutral_{i}"
            part = folder/(name+"_edges.txt")
            text = neutral_phase(graph.read_text(), i)
            if not read:
                part.write_text(text)
            check(part.read_text() == text, "phase input")
            yield name, entries, part, {i}


def search(ex, folder, *, read=False, cuda=False, audit=False):
    inputs = c.write_inputs(ex, folder, read)
    totals, hits = [], []
    for name, entries, graph, labels in partitions(folder, inputs, read):
        for f in range(2):
            stem = f"{name}_{f}"
            path = folder/(stem+"_prefix.txt")
            size_file = folder/(stem+"_audit.txt")
            if not read:
                c.dl.db.run("decimal_tracking", "prefixes", DEPTH, f, ROUNDS,
                            source=graph, output=path)
            if not read or audit:
                result = c.dl.db.run("audit_decimal_caps", DEPTH, f, ROUNDS, path, source=graph)
                if not read:
                    size_file.write_text(result)
                check(size_file.read_text() == result, "independent prefix audit")
            size = int(size_file.read_text())
            check(size > 0, "missing prefixes")
            info = dict(exterior=name, parity=f, prefixes=size, file=c.dl.db.digest(path), runs=[])
            for cap in (28, 29):
                m = cap-1+f
                out = folder/f"{stem}_cap{cap}.txt"
                if not read:
                    binary = "cuda_fixed" if cuda else "decimal_fixed"
                    c.dl.db.run(binary, m, m, ROUNDS, DEPTH, path, "--cap", cap,
                                source=entries, output=out)
                found, counts = c.fixed.collect(out, labels, m, m, ROUNDS, DEPTH, size)
                check(not found or (cap == 29 and name == "nine" and f == 1),
                      "new family or smaller cap")
                hits.extend(found)
                trials = size*19**(m//2-DEPTH)*(10 if m % 2 else 1)
                info["runs"].append(dict(cap=cap, gap=m, trials=trials,
                                         surviving_from_two=counts[m]))
            print(name, f, size, flush=True)
            totals.append(info)
    return summarize(ex, sorted(hits), totals)


def summarize(ex, hits, totals):
    expected = [(name, f) for name in ("nine", *(f"neutral_{i}" for i in range(12)))
                for f in (0, 1)]
    check([(g["exterior"], g["parity"]) for g in totals] == expected, "incomplete partition")
    counts, trials = Counter(), Counter()
    for group in totals:
        n, f = group["prefixes"], group["parity"]
        counts[group["exterior"].split("_")[0], f] += n
        for cap, run in zip((28, 29), group["runs"], strict=True):
            m = cap-1+f
            check(run["gap"] == m and cap == run["cap"] and
                  run["trials"] == n*19**(m//2-DEPTH)*(10 if m % 2 else 1), "trial count")
            row = run["surviving_from_two"]
            yes = group["exterior"] == "nine" and cap == m == 29
            check(len(row) == c.fixed.LIMIT-1 and run["trials"] >= row[0] and
                  row == sorted(row, reverse=True) and row[-1] >= 0 and
                  row[5] == (len(hits) if yes else 0) and row[6] == 0, "survival totals")
            trials[cap] += run["trials"]
    check(all(h[0] == 29 and h[3] == 7 for h in hits), "gap or duration")
    answer, table = c.summarize(ex, ROUNDS, 29, hits, totals)
    return dict(depth=DEPTH, counts={f"{n}_{f}": k for (n, f), k in counts.items()},
                trials={str(t): k for t, k in trials.items()}, minima=[answer]), table


def replay(ex):
    data = json.loads(REPORT.read_text())
    hits = []
    for line in PROFILES.read_text().splitlines():
        r, m, tag, code, *depths = map(int, line.split())
        check(r == ROUNDS and len(depths) == 2*r, "seven-round profile")
        hits.append((m, tag, code, r))
    return summarize(ex, sorted(hits), data["minima"][0]["census"])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--read", type=Path)
    g.add_argument("--keep", type=Path)
    p.add_argument("--cuda", action="store_true")
    p.add_argument("--audit", action="store_true")
    p.add_argument("--lean", action="store_true")
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    if args.cuda and not args.keep:
        p.error("--cuda requires --keep")
    if args.audit and not args.read:
        p.error("--audit requires --read")
    if args.write and not (args.read or args.keep):
        p.error("--write requires a full set of results")
    ex = c.track.Exterior()
    if args.read or args.keep:
        data, table = search(ex, args.read or args.keep, read=bool(args.read),
                             cuda=args.cuda, audit=args.audit)
    else:
        data, table = replay(ex)
    store(REPORT, data, args.write)
    if args.write:
        PROFILES.write_text(table)
    check(PROFILES.read_text() == table, "profile replay")
    print("Replayed", data["minima"][0]["digits"]["profiles"], "literal profiles.", flush=True)
    if args.lean:
        c.proof(data, args.write, seven=True)


if __name__ == "__main__":
    main()
