"""Capped exact normalized-image compositions, with complete graph certificates."""

import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.repeated_core_images import (
    ExactCoreImageLanguage, NextCoreImageLanguage, closure_summary, language_contains,
)


def encode(value):
    if isinstance(value, frozenset):
        items = [encode(item) for item in value]
        return {"set": sorted(items, key=lambda item: json.dumps(item, separators=(",", ":")))}
    if isinstance(value, tuple):
        return [encode(item) for item in value]
    return value


def decode(value):
    if isinstance(value, dict):
        return frozenset(decode(item) for item in value["set"])
    if isinstance(value, list):
        return tuple(decode(item) for item in value)
    return value


def certificate(language):
    states = list(language.padding_depths)
    indices = {state: index for index, state in enumerate(states)}
    return {
        "summary": closure_summary(language),
        "raw_states": [encode(state) for state in states],
        "shortest_depths": [language.padding_depths[state] for state in states],
        "edges": {str(indices[source]): [indices[target] for target in targets]
                  for source, targets in language.padding_edges.items()},
        "initial_raw_state": indices[None],
    }


def main():
    graphs, initial_probes, complete, witnesses, controls = [], [], [], [], []
    for base in (2, 14, 20, 24, 26, 36):
        first = ExactCoreImageLanguage(base)
        second = NextCoreImageLanguage(first, max_padding_states=5000, max_padding_seconds=2)
        assert second.complete
        complete.append(closure_summary(second))
        graphs.append(certificate(second))
        third = NextCoreImageLanguage(second, max_padding_states=5000, max_padding_seconds=2)
        initial_probes.append(closure_summary(third))
        if not third.complete:
            third = NextCoreImageLanguage(second, max_padding_states=20000, max_padding_seconds=10)
        assert third.complete
        complete.append(closure_summary(third))
        graphs.append(certificate(third))
        fourth = NextCoreImageLanguage(third, max_padding_states=5000, max_padding_seconds=2)
        initial_probes.append(closure_summary(fourth))
        if base in (14, 20, 24, 36):
            witnesses.append({"base": base, "width": 2, "value": 1,
                              "depth_one": language_contains(first, 1, 2),
                              "depth_two": language_contains(second, 1, 2),
                              "depth_three": language_contains(third, 1, 2)})
            assert witnesses[-1]["depth_one"] and witnesses[-1]["depth_two"]
            assert not witnesses[-1]["depth_three"]
        for width, value in (((2, 1), (3, 5), (8, 115)) if base == 2 else
                             (((3, 4427), (4, 239707)) if base == 26 else ())):
            accepted = [language_contains(item, value, width) for item in (first, second, third)]
            assert all(accepted)
            controls.append({"base": base, "width": width, "value": value,
                             "accepted_depths": [1, 2, 3]})
    result = {
        "status": "complete_through_depth_three_for_selected_bases",
        "proof_document": "docs/repeated-core-image-languages.md",
        "complete_closures": complete,
        "capped_explorations": initial_probes,
        "strict_third_image_witnesses": witnesses,
        "positive_controls": controls,
        "scope": "Every complete graph gives a sufficient padding bound at that fixed image depth. Capped graphs cannot decide membership. No uniform arbitrary-depth bound, image stabilization, or trajectory termination is inferred.",
        "graph_certificate": "results/repeated_core_image_graphs.json.gz",
    }
    (ROOT/"results/repeated_core_images.json").write_text(json.dumps(result, indent=2)+"\n")
    with gzip.open(ROOT/"results/repeated_core_image_graphs.json.gz", "wt", encoding="utf-8") as stream:
        json.dump({"graphs": graphs, "encoding": "Lists are tuples; {set:[...]} denotes a frozenset."}, stream)
    print(json.dumps({"complete_closures": [
        {key: row[key] for key in ("base", "predecessor_depth", "padding_states_discovered",
                                   "padding_edges", "maximum_shortest_padding_depth")}
        for row in complete], "strict_third_image_witnesses": witnesses,
        "positive_controls": controls, "capped_explorations": initial_probes}))


if __name__ == "__main__":
    main()
