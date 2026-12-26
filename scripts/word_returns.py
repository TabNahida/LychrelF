"""Check the least bases for several growing words and reproduce the short censuses."""
from __future__ import annotations

import argparse
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.paired import carry_word, exterior_steps, modes  # noqa: E402
from scripts.native import executable  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/word_returns.json"
LIMITS = {4: 100001, 5: 2000000, 7: 100001}


def binary():
    """Exhaust each schedule separately. No assumption on the next round."""
    result = []
    for period in (2, 6):
        for word in product("01", repeat=period):
            if word.count("1")*2 < period or any(word > word[j:]+word[:j] for j in range(1, period)):
                continue
            bits = "".join(word)
            pattern = modes(bits)
            stack = [()]
            graph, loops = {}, []
            while stack:
                q = stack.pop()
                if q in graph:
                    continue
                edges = list(exterior_steps(2, pattern, q))
                if q in edges:
                    c = carry_word(2, pattern, q)
                    check(c and edges.count(q) == 1, "nonneutral or ambiguous binary loop")
                    loops.append(c)
                    edges.remove(q)
                graph[q] = set(edges)
                stack.extend(edges)
            left = set(graph)
            while left:
                sinks = {q for q in left if not graph[q] & left}
                check(sinks, "nontrivial binary circuit")
                left -= sinks
            check(loops == ([bits] if bits == "01"*(period//2) else []), "binary cut")
            result.append(dict(schedule=bits, vertices=len(graph), steady=loops))
    return result


def cases():
    """The only remaining cases after endpoint bounds and one- and two-run tests."""
    for period, growth, top in ((5, 3, 4), (6, 3, 3), (6, 4, 3), (7, 3, LIMITS[7]), (7, 4, 4)):
        for word in product("01", repeat=period):
            if word.count("1") == growth and all(word <= word[j:]+word[:j] for j in range(1, period)):
                yield "".join(word), 3, top


def read(name):
    return json.loads((ROOT / "results" / (name+".json")).read_bytes())


def summarize(text):
    out = []
    for (bits, lo, hi), row in zip(cases(), text.splitlines(), strict=True):
        w, *points = row.split()
        a, b, trees, nodes, more, keys, first, second = map(int, points)
        check((w, a, b) == (bits, lo, hi) and min(map(int, points)) >= 0, "wrong schedule")
        check(trees+more == hi-lo+1, "incomplete census")
        if more:
            check(len(w) in (5, 7) and w.count("1") == 3, "unexpected residual case")
        out.append(dict(schedule=w, minimum=a, maximum=b, trees=trees, tree_cuts=nodes,
                        residual=more, triple_cuts=keys, first_search=first, audit_search=second))
    pairs = read("paired_short")
    four = read("period_four_census")
    five = read("short_periods")
    check(four["limit"] == LIMITS[4] and five["limits"]["5"] == LIMITS[5], "one-run limits")
    for key in ("primary", "audit"):
        check([(r["period"], r["minimum"], r["maximum"]) for r in pairs[key]] ==
              [(p, 17 if p == 4 else 5, top) for p, top in LIMITS.items()], "paired limits")
    extra = {4: {r["base"] for r in four["witnesses"] if r["schedule"] == "0001"},
             5: {r[0] for r in five["rows"] if r[1] == "00001" and any(r[6:])},
             7: set()}
    census = []
    for p, top in LIMITS.items():
        combined = set(pairs["combined_bases"][str(p)]) | extra[p]
        census.append(dict(period=p, through=top, count=len(combined),
                           growth_one=sorted(extra[p]), bases=sorted(combined)))
    check([row["count"] for row in census] == [165, 2, 1], "unexpected counts")
    return dict(census=census, binary=binary(), residual_search=out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    jobs = "".join(f"{w} {a} {b}\n" for w, a, b in cases())
    with executable("word_returns", bin_dir=args.bin_dir) as program:
        report = summarize(subprocess.check_output([program], input=jobs, text=True))
    store(REPORT, report, args.write)
    for row in report["census"]:
        print(row["period"], "steps through", row["through"], "found", row["count"], "bases")


if __name__ == "__main__":
    main()
