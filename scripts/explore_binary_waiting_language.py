"""Bounded controls for a possible regular-language waiting invariant.

This experiment is not a language-inclusion certificate.
"""
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_reinjection_structure import prefix
from lychrelf.binary_variable_returns import actual_gap_pair
from lychrelf.binary_waiting_loops import normalize_middle


@lru_cache(None)
def image(width):
    return frozenset(row["middle"] for x in range(1 << width)
                     if (row := prefix(x, width, 16))["status"] == "prefix_complete")


@lru_cache(None)
def language(depth, width):
    if width - depth < 4:
        return frozenset()
    if depth == 0:
        return image(width - 2)
    return frozenset(row["middle"] for x in language(depth - 1, width - 1)
                     if (row := actual_gap_pair(x, width - 1))["kind"] == "loop")


def probe(depth, maximum_input_width=18):
    visited = 0
    for width in range(2, maximum_input_width + 1):
        output_width = width + 2 + depth
        for value in sorted(language(depth, output_width)):
            visited += 1
            normalized, n, padding = normalize_middle(value, output_width)
            if padding >= 3 or (normalized, n) in ((5, 3), (13, 4)):
                continue
            stripped, stripped_width = value, output_width
            for _ in range(padding + 1):
                if any(stripped in language(j, stripped_width) for j in range(depth)):
                    break
                stripped = (stripped - (1 << (stripped_width - 1))) // 2
                stripped_width -= 2
            else:
                return {"depth": depth, "status": "counterexample", "visited_distinct_outputs": visited,
                        "input_width": width, "output": [value, output_width],
                        "normalized": [normalized, n], "padding": padding}
    return {"depth": depth, "status": "bounded_inclusion_only", "visited_distinct_outputs": visited,
            "maximum_input_width": maximum_input_width, "all_width_inclusion_proved": False}


def main():
    rows = [probe(depth) for depth in range(1, 5)]
    assert [r["status"] for r in rows] == ["counterexample"] * 3 + ["bounded_inclusion_only"]
    sources = ("scripts/explore_binary_waiting_language.py", "lychrelf/binary_reinjection_structure.py",
               "lychrelf/binary_variable_returns.py", "lychrelf/binary_waiting_loops.py")
    data = {"schema": "binary-waiting-language-probe-v1", "rows": rows,
            "all_gap_padding_proved": False,
            "source_hashes": {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in sources}}
    (ROOT / "results/binary_waiting_language_probe.json").write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps(rows), flush=True)


if __name__ == "__main__":
    main()
