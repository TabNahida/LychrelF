#!/usr/bin/env python3
"""Check the precise ends and shortest literal formulas with one overflow."""
from collections import defaultdict
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.period_three_word import shortest_path
from scripts.verify_odd_short_entries import advance, value


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def last_pairs(b, d, previous, last):
    p = len(last)//2
    ds = [d*(2**i) % (b-1) for i in range(p)]
    sign = 1-2*int(2*ds[-1] >= b)
    check(list(last) == [d+sign]+ds[1:]+[d-sign]+ds[1:], "last pair")
    check(previous[0] != previous[p], "missing mismatch")
    for i in range(p):
        q = previous[i]+previous[i+p]
        check(sign*(q-2*ds[i]) >= ((b-1) >> (p-1-i)), "pair-sum displacement")
        if i:
            check(previous[i] != ds[i] and previous[i+p] != ds[i], "trimmed too far")
    return True


def check_shortening(b, d, path):
    """Directly construct all trimmed phases and the intervening odd word."""
    p = len(path[0])//2
    w = len(path)
    last_pairs(b, d, *path[-2:])

    def word(i, k):
        if i:
            use, mid = path[:-1], [2**i*d % (b-1)]*k
        elif k == -1:
            use, mid = path[:-1], [d]
        else:
            use, mid = path, [d]*k
        return [r[i+p] for r in use]+mid+[r[i] for r in reversed(use)]

    for k in (0, 1, 2):
        a = word(1, k)
        for i in range(1, p+1):
            check(a == word(i%p, k-int(i == p)), "intermediate")
            check(a[0] and a != a[::-1], "palindrome")
            a = advance(b, a)
        check(a == word(1, k+1), "short return")
    return [word(i, 0) for i in range(1, p)]


def verify():
    languages = json.loads((ROOT/"results/period_three_languages.json").read_text())
    checked = 0
    minima = []
    for graph in languages:
        b = graph["base"]
        parents = defaultdict(list)
        for u, v, *pair in graph["arcs"]:
            parents[v].append((u, pair))
        for end, d in graph["ends"].items():
            for u, last in parents[int(end)]:
                if u == int(end):
                    continue
                check(bool(parents[u]), "one-layer path")
                for _, previous in parents[u]:
                    last_pairs(b, d, previous, last)
                    checked += 1
        path, d = shortest_path(graph)
        words = check_shortening(b, d, path)
        if len(path) == 10:
            check(len(graph["arcs"]) == 11 and graph["vertices"] == 11, "nonunique graph")
            minima.extend((b, value(b, word)) for word in words)
        else:
            check(len(path) > 10 and b**(2*len(path)-3) > 9213**18, "smaller word")
    check(len(minima) == 2 and all(b == 9213 for b, _ in minima), "minimum bases")
    minimum = min(x for _, x in minima)
    check(minimum == 76230621770439473748184958173324645753214220825228935260965910072586008,
          "smallest integer")
    extra = 0
    rows = json.loads((ROOT/"results/short_periods_audit.json").read_text())["witnesses"]
    for row in rows:
        if row["schedule"].count("1") != 1:
            continue
        b, w = row["base"], row["width"]
        digits, phase = row["seed"], []
        for _ in row["schedule"]:
            phase.append(digits)
            digits = advance(b, digits)
        path = [[a[-i-1] for a in phase]+[a[i] for a in phase] for i in range(w)]
        check_shortening(b, row["digit"], path)
        extra += 1
    return dict(terminal_layer_pairs=checked, period_three_bases=len(languages),
                other_witnesses=extra, minimum_formulas=minima)


if __name__ == "__main__":
    print(verify())
