#!/usr/bin/env python3
"""Compute the complete period-six base-197 grammar and counting quotient."""
from pathlib import Path
import argparse
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.one_run_cuts import contract_paths, necklaces
from scripts.native import one_run_graphs


def grammar(graph, ends):
    arcs = {}
    for u, v, layers in contract_paths(graph, ends):
        # Digits across phases, first low then high, outermost layer first.
        arcs.setdefault(u, []).append([v, [x+y for x, y in layers]])
    classes = {u: int(u in ends) for u in arcs}
    while True:
        ids = {}
        new = {}
        for u, edges in arcs.items():
            lengths = tuple(sorted((len(path), classes[v]) for v, path in edges))
            new[u] = ids.setdefault((u in ends, lengths), len(ids))
        if classes == new:
            break
        classes = new
    return dict(arcs=arcs, terminal_digits=ends, classes=classes,
                counting_graph=[dict(accept=accept, transitions=edges)
                                for accept, edges in ids])


def build(bin_dir=None):
    rows, result = [], None
    patterns = (bits for p in (3, 6) for g in range(1, p//2+1) for bits in necklaces(p, g))
    digits = range(28, 196, 28)
    for pattern, counts, graph, ends in one_run_graphs(197, patterns, digits, bin_dir=bin_dir):
        rows.append(dict(pattern=pattern, **counts))
        if ends:
            if pattern != "010101":
                raise ValueError("unexpected accepting schedule")
            result = grammar(graph, ends)
    if not result:
        raise ValueError("missing grammar")
    return dict(base=197, minimum_period=6, overflow="010101", graphs=rows, **result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    data = build(parser.parse_args().bin_dir)
    path = ROOT / "results/base197_one_run.json"
    path.write_text(json.dumps(data, separators=(",", ":"))+"\n")
    print(len(data["graphs"]), "graphs,", len(data["arcs"]), "junctions")
