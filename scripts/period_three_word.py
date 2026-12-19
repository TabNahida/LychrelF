#!/usr/bin/env python3
"""Read off an ordinary period-three Lychrel word in a certified base."""
import argparse
import json
from pathlib import Path

LANGUAGES = Path(__file__).resolve().parents[1] / "results/period_three_languages.json"


def shortest_path(data):
    """Return the first shortest accepting sequence of labels."""
    graph = [[] for _ in range(data["vertices"])]
    for u, v, *label in data["arcs"]:
        graph[u].append((v, label))
    parents = {0: None}
    queue = [0]
    for u in queue:
        if str(u) in data["ends"]:
            d = data["ends"][str(u)]
            result = []
            while u:
                u, label = parents[u]
                result.append(label)
            return result[::-1], d
        for v, a in graph[u]:
            if v not in parents:
                parents[v] = u, a
                queue.append(v)
    raise ValueError("no accepting path")


def period_three_word(base=9213, k=0, *, short=True):
    """A most-significant-first word satisfying T^3 W(k) = W(k+1)."""
    if type(k) is not int or k < 0 or type(base) is not int:
        raise ValueError("integer base and nonnegative integer k required")
    for data in json.loads(LANGUAGES.read_text()):
        if data["base"] == base:
            path, d = shortest_path(data)
            if short:
                # The final pair of phase one is already part of the run.
                path, d, i = path[:-1], 2*d % (base-1), 1
            else:
                i = 0
            return ([a[i+3] for a in path]+[d]*k+
                    [a[i] for a in reversed(path)])
    newer = LANGUAGES.with_name("lifted_one_overflow.json")
    for item in json.loads(newer.read_text())["witnesses"]:
        if item["base"] == base and item["schedule"] == "001":
            digit, w = item["digit"], item["width"]
            seed = item["seed"]
            if short:
                # Obtain phase one directly by a single reverse-and-add.
                carry, low = 0, []
                for x, y in zip(seed, reversed(seed)):
                    carry, a = divmod(x+y+carry, base)
                    low.append(a)
                digit = 2*digit % (base-1)
                if carry or low[w-1:w+1] != [digit]*2:
                    raise ValueError("noncanonical first phase")
                seed, w = (low[:w-1]+low[w+1:])[::-1], w-1
            return seed[:w]+[digit]*k+seed[w:]
    raise ValueError("base absent from period-three catalogue")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=int, nargs="?", default=9213)
    parser.add_argument("-k", type=int, default=0)
    parser.add_argument("--phase-zero", action="store_true",
                        help="use both complete flanks at the common cut")
    args = parser.parse_args()
    print(json.dumps(period_three_word(args.base, args.k, short=not args.phase_zero)))
