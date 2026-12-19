#!/usr/bin/env python3
"""Generate ordinary base-197 Lychrel words from arbitrary binary strings."""
import argparse
import json
from pathlib import Path

GRAMMAR = Path(__file__).resolve().parents[1] / "results/base197_one_run.json"


def base197_word(code="", k=0, *, grammar=None):
    """Return most-significant-first digits. Six steps increase k by three."""
    if not isinstance(code, str) or set(code) - set("01"):
        raise ValueError("code must be a binary string")
    if type(k) is not int or k < 0:
        raise ValueError("k must be a nonnegative integer")
    if grammar is None:
        grammar = json.loads(GRAMMAR.read_text())
    groups = grammar["classes"]
    route = [1, 2, 3, 4, 5]
    for bit in code:
        route.extend([10, 12, 3, 4, 5] if bit == "0" else [10, 12, 13, 11, 5])
    route.extend([10, 14, 15])
    u, path = "0", []
    for group in route:
        # Where there are three equivalent initial choices, take the first.
        v, labels = next((v, labels) for v, labels in grammar["arcs"][u]
                         if groups[str(v)] == group)
        path.extend(labels)
        u = str(v)
    d = grammar["terminal_digits"][u]
    return [a[6] for a in path] + [d]*k + [a[0] for a in reversed(path)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("code", nargs="?", default="")
    parser.add_argument("-k", type=int, default=0)
    args = parser.parse_args()
    print(json.dumps(base197_word(args.code, args.k)))
