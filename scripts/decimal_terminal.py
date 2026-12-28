"""Verify sharp all-width bounds by stopping four rounds before the end.

The prefix graph is read in both roles. Outgoing scores bound the remaining
duration. Incoming scores bound the excess already accumulated since an
arbitrary starting phase. Neither array is trusted without checking its
inequalities against integer block arithmetic.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_lifetime as dl, decimal_neutral as dn  # noqa: E402
from scripts import decimal_tracking as dt  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_terminal.json"
MISSING = -1_000_000


def incoming(file, p, scores, minimum, bonus=0):
    growth, carry, fee = dl.SYSTEMS[p]
    rows = [{} for _ in growth]
    inside = [set() for _ in growth]
    with file.open() as f:
        for line in f:
            i, word, *values = line.split()
            i, q = int(i), dl.decode(word)
            check(0 <= i < p and q not in rows[i] and len(values) == p, "incoming record")
            v = tuple(map(int, values))
            check(2*len(q) <= minimum, "uncovered short word before the terminal test")
            check(all(x >= MISSING for x in v) and v[i] >= 0, "initial incoming score")
            rows[i][q] = v
            inside[i].update(q[:j] for j in range(len(q)))
    for i, tree in enumerate(rows):
        for q in sorted(inside[i], key=len, reverse=True):
            check(q not in tree, "overlapping leaves")
            # Every extension is allowed at an unspecified prefix. An
            # incoming lower requirement must hold at all its descendants.
            kids = [tree[q+(a,)] for a in range(0 if q else 10, 19)]
            tree[q] = tuple(map(min, zip(*kids, strict=True)))
        check(tree.keys() == scores[i].keys(), "different prefix partitions")
    previous = [dict() for _ in growth]
    moves = 0
    for i, tree in enumerate(rows):
        j = (i+1)%p
        for q, current in tree.items():
            if q in inside[i]:
                continue
            for dest, loss in set(dl.destinations(q, int(growth[i]), carry[i] != carry[j])):
                lower = dl.get_bound(rows[j], dest)
                extra = bonus if not i and q[:8] != dl.SIGNATURE else 0
                delta = fee+extra-p*loss
                if current[j] != MISSING:
                    # Last arc of a nonempty whole-round walk, indexed by
                    # its final phase. Widen a specified prefix to its leaf.
                    while dest not in rows[j]:
                        dest = dest[:-1]
                    past = current[j]+delta
                    check(past%p == 0 and past > MISSING, "whole-round charge")
                    previous[j][dest] = max(previous[j].get(dest, MISSING), past)
                check(all(x == MISSING or y != MISSING and y >= x+delta
                          for x, y in zip(current, lower, strict=True)), "incoming inequality")
                moves += 1
    diagonal, positive = {}, {}
    for i, tree in enumerate(rows):
        for q, v in tree.items():
            if q not in inside[i]:
                diagonal[i, q] = v[i]
                positive[i, q] = max(previous[i].get(q[:k], MISSING) for k in range(len(q)+1))
                check(positive[i, q] <= v[i], "positive length")
    return diagonal, positive, moves



def prepare(folder, p, read):
    source = folder/f"partition{p}.txt"
    future = folder/f"scores{p}.txt"
    if p == 11:
        partition = "".join(s[3:] for s in dl.TREE.read_text().splitlines(True) if s.startswith("11 "))
    else:
        partition = dt.TREE.read_text()
    if not read:
        source.write_text(partition)
        dl.db.run("decimal_lifetime", p, 0, source=source, output=future)
    check(source.read_text() == partition, "wrong input partition")
    return dl.certify(future, p, 0)


def restrict(folder, first, values, summary, read, bonus=0):
    p, m = first["period"], first["gap"]
    _, carry, fee = dl.SYSTEMS[p]
    source = folder/f"partition{p}.txt"
    past = folder/(f"plus{p}.txt" if bonus else f"incoming{p}.txt")
    if not read:
        dl.db.run("decimal_lifetime", p, bonus, "incoming", source=source, output=past)
    diagonal, positive, moves = incoming(past, p, values, m, bonus)
    check(moves == summary["transitions"], "transition census")
    check(first["rounds"] == 4 and len(first["cases"]) == first["profiles"] > 0, "terminal cases")
    reached = Counter()
    for i, digits, _, _ in first["cases"]:
        q = tuple(dl.ALPHABET.index(c) for c in digits)
        if carry[i] == "1":
            q = tuple(18-v for v in q)
        while q and (i, q) not in diagonal:
            q = q[:-1]
        check(diagonal[i, q] == 0, "potential at minimum")
        reached[positive[i, q]] += 1

    profile, candidates = Counter(), defaultdict(set)
    equality = defaultdict(set)
    considered = 0
    for (i, q), v in diagonal.items():
        gain, rem = divmod(v, p)
        check(not rem, "whole rounds")
        profile[gain] += 1
        raw = tuple(18-z for z in q) if carry[i] == "1" else q
        for width in range(m+1, m+gain):
            considered += 1
            if fee*4*p-p*width <= values[i][q][min(dl.CAP, width)]:
                candidates[width].add((i, raw))
        # For a strictly positive number of preceding rounds we can use
        # the last incoming transition. Record possible equality at m+gain.
        width = m+gain
        if (gain and positive[i, q] == v and
                fee*4*p-p*width <= values[i][q][min(dl.CAP, width)]):
            equality[width].add((i, raw))
    stats = dict(period=p, depth=first["depth"], gap=m, fee=fee, bonus=bonus,
                 constant=m-4*fee, leaves=len(diagonal), max_pairs=max(len(q) for _, q in diagonal),
                 transitions=moves, excess={str(a):b for a, b in sorted(profile.items())},
                 minimum_profiles=first["profiles"], candidates=considered,
                 remaining={str(w):len(c) for w, c in sorted(candidates.items())},
                 positive_at_minimum={str(a):b for a, b in sorted(reached.items())})
    return candidates, stats, equality, reached[0]


def exclude(folder, p, jobs, read, extra=False):
    prefix = "weighted" if extra else f"limit{p}"
    for m, inputs in sorted(jobs.items()):
        if not inputs:
            continue
        path = folder/f"{prefix}_{m}.txt"
        blob = "".join(f"{i} "+ "".join(chr(97+x) for x in q)+"\n" for i, q in sorted(inputs))
        if not read:
            path.write_text(blob)
        check(sorted(path.read_text().splitlines(True)) == sorted(blob.splitlines(True)),
              "missing or extra prefixes")
        for num, name in enumerate(dn.DIRECTIONS):
            if extra:
                out = folder/f"{name}_weighted_{m}.txt"
            else:
                out = folder/f"{name}_{p}_{m}.txt"
            if not read:
                dl.db.run(name, p, 4, m, "--prefixes", path, output=out)
            check(not dn.read_hits(out, p, m), "violating suffix")
        print(p, m, len(inputs), "excluded", flush=True)


def deviation(first):
    """Count phase-zero charges through the first 44 steps only."""
    growth, carry, _ = dl.SYSTEMS[11]
    counts = Counter()
    for start, digits, z, _ in first["cases"]:
        q = tuple(dl.ALPHABET.index(c) for c in digits)
        s = dl.strip(dl.sample(q, z))
        total = 0
        for t in range(44):
            i = (start+t)%11
            if i == 0 and dl.sums(s)[:8] != dl.SIGNATURE:
                total += 1
            x = dl.add(s, int(growth[i]), int(carry[i]))
            check(x is not None, "short witness")
            s = dl.strip(x)
        counts[total] += 1
    check(counts[4] and max(counts) == 4, "no four-charge example")
    return [counts[j] for j in range(5)]


def tables(folder, first, read):
    p = first["period"]
    scores, facts = prepare(folder, p, read)
    jobs, stats, border, exact = restrict(folder, first, scores, facts, read)
    print("unweighted", p, sum(map(len, jobs.values())), flush=True)
    if p == 12:
        return stats, jobs, {}
    weighted, plus, _, _ = restrict(folder, first, scores, facts, read, 11)
    check(all(v <= weighted.get(m, set()) for m, v in jobs.items()), "weighted inclusion")
    # Even equality in the unweighted bound is impossible at R > 4.
    # Each possible equality at a larger terminal width would strictly
    # violate the weighted bound on the prefix, so it was tested as well.
    check(not exact and all(v <= weighted.get(m, set()) for m, v in border.items()),
          "unexcluded equality")
    extra = {m: v-jobs.get(m, set()) for m, v in weighted.items()}
    stats.update(weighted=plus, extra=sum(map(len, extra.values())),
                 equality_tested=sum(map(len, border.values())), equality_only_four=True,
                 final_deviations=deviation(first))
    print("weighted extra", stats["extra"], "boundary", stats["equality_tested"], flush=True)
    return stats, jobs, extra


def verify(folder, read=False):
    folder.mkdir(parents=True, exist_ok=True)
    records = json.loads(dn.REPORT.read_text())
    result = []
    for first in records["minima"]:
        if first["rounds"] != 4:
            continue
        p = first["period"]
        stats, jobs, extra = tables(folder, first, read)
        exclude(folder, p, jobs, read)
        exclude(folder, p, extra, read, True)
        result.append(stats)
    check([(v["period"], v["gap"]) for v in result] == [(11, 25), (12, 19)], "minima")
    return dict(neutral=dl.db.digest(dn.REPORT), signature=list(dl.SIGNATURE), systems=result)


def proof(write):
    modules = ["DecimalTerminal"]
    keys = ["terminal", "Scores.accumulate", "Scores.bound", "eleven", "strict", "weighted", "twelve"]
    kernels = dn.batch.proof_replay
    with TemporaryDirectory() as tmp:
        info = kernels.verify(Path(tmp), modules, ["DecimalTerminal."+k for k in keys])
    info["sha256"] = kernels.replay.digest(ROOT/"formal/DecimalTerminal.lean")
    store(ROOT/"results/decimal_terminal_lean.json", info, write)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--read", type=Path, help="check previously saved runs")
    group.add_argument("--keep", type=Path, help="save the tables and search results")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        info = verify(args.read or args.keep or Path(tmp), bool(args.read))
    store(REPORT, info, args.write)
    if args.lean:
        proof(args.write)


if __name__ == "__main__":
    main()
