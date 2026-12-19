#!/usr/bin/env python3
"""Reconstruct every base-13 one-run cut graph through period ten."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.base13 import BLOCKS, ROUTES, base13_word
from lychrelf.one_run_cuts import contract_paths, necklaces
from scripts.native import one_run_graphs

ALPHABET = "0123456789ABC"
NAMES = {0: "R", 71: "O", 312: "A", 4875: "B", 3559: "C", 11544: "D",
         9691: "X", 18466: "Y"}


def labels(graph, ends):
    result = {}
    for source, dest, path in contract_paths(graph, ends):
        key = NAMES[source] + NAMES[dest]
        if key in result:
            raise ValueError("parallel contracted arcs")
        result[key] = [
            ["".join(ALPHABET[high[i]] for low, high in path),
             "".join(ALPHABET[low[i]] for low, high in reversed(path))]
            for i in range(10)]
    expected = {**BLOCKS, "XX": ("8", "8"), "YY": ("4", "4")}
    if {k: tuple(v[0]) for k, v in result.items()} != expected:
        raise ValueError("unexpected phase-zero words")
    return result


def build(bin_dir=None):
    rows, arcs = [], {}
    patterns = (bits for p in (6, 8, 10) for bits in necklaces(p, 3))
    for bits, counts, graph, ends in one_run_graphs(13, patterns, (4, 8), bin_dir=bin_dir):
        rows.append(dict(pattern=bits, **counts, digits=sorted(ends.values())))
        if ends:
            if bits != "0010000101" or ends != {18466: 4, 9691: 8}:
                raise ValueError("unexpected acceptance")
            arcs = labels(graph, ends)
    if not arcs:
        raise ValueError("no solution")
    return dict(base=13, minimum_period=10, growth=3, overflow="0010000101",
                graphs=rows, junctions=NAMES, arcs=arcs, routes=ROUTES,
                seeds={name: base13_word(branch=name) for name in ROUTES})


if __name__ == "__main__":
    path = ROOT / "results/base13_one_run.json"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    data = build(parser.parse_args().bin_dir)
    path.write_text(json.dumps(data, indent=2) + "\n")
    print(len(data["graphs"]), "graphs,", len(data["arcs"]), "contracted arcs")
