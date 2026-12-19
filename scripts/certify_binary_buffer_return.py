"""Save constructive return witnesses and a finite-depth recurrence control."""

from collections import defaultdict, deque
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.binary_buffer_return import buffer_depth, pair_carry_witness, return_walk


def finite_depth_cycle():
    record = json.loads(gzip.decompress((ROOT/"results/binary_three_cluster_product_probe.json.gz").read_bytes()))
    layer = record["layers"][-1]
    assert layer["width"] == 19
    states = layer["states"]
    retained = set(layer["retained_indices"])
    adjacency = defaultdict(list)
    for source, target, first in layer["edges"]:
        if source in retained and target in retained:
            adjacency[source].append((target, first))
    sources = sorted(i for i in retained if states[i][:2] == [0, 0]
                     and buffer_depth(states[i][2:], 19) == 8)
    checked = []
    for gap in range(4, 9):
        word = [1, 0, 1, 0, 1, 1]+[0]*gap
        returns = []
        for initial in sources:
            paths = {initial: [initial]}
            for step, first in enumerate(word):
                following = {}
                for source, path in paths.items():
                    for target, label in adjacency[source]:
                        if label != first:
                            continue
                        if step >= 6:
                            if step == len(word)-1:
                                if target != initial:
                                    continue
                            elif states[target][:2] != [2, 2]:
                                continue
                        following[target] = path+[target]
                paths = following
            if initial in paths:
                returns.append(paths[initial])
        checked.append({"gap": gap, "sources_checked": len(sources),
                        "one_segment_self_returns": len(returns)})
        if returns:
            path = returns[0]
            vertices = [states[i] for i in path]
            return {"width": 19, "start_buffer_depth": 8, "double_gap": gap,
                    "states": vertices, "state_indices": path,
                    "pair_carries": [pair_carry_witness(19, a[2:], b[2:], first)
                                     for a, b, first in zip(vertices, vertices[1:], word)],
                    "bounded_discovery": checked,
                    "scope": "A local recurrent counterexample to strict depth increase; no actual integer trajectory or extension beyond width 19 is asserted."}
    raise AssertionError("the saved finite graph did not supply the expected control")


def shortest_shadow_returns():
    frozen = json.loads(gzip.decompress((ROOT/"results/binary_three_cluster_product_probe.json.gz").read_bytes()))
    rows = []
    for layer in frozen["layers"]:
        width = layer["width"]
        if width < 15:
            continue
        states, retained = layer["states"], set(layer["retained_indices"])
        initial = states.index([0, 0, 6, 3*2**(width-2)])
        adjacency = defaultdict(list)
        for source, target, first in layer["edges"]:
            if source in retained and target in retained:
                adjacency[source].append((target, first))
        reached = {initial}
        for first in (1, 0, 1, 0, 1, 1):
            reached = {b for a in reached for b, label in adjacency[a] if label == first}
        prefix_states = len(reached)
        queue, seen = deque((a, 0) for a in reached), set(reached)
        while queue:
            source, gap = queue.popleft()
            if source == initial:
                rows.append({"width": width, "prefix_targets": prefix_states,
                             "shortest_recorded_gap": gap})
                break
            for target, first in adjacency[source]:
                if first or (states[target][:2] != [2, 2] and target != initial):
                    continue
                if target not in seen:
                    seen.add(target)
                    queue.append((target, gap+1))
        else:
            raise AssertionError("no shadow return in the saved graph")
    return rows


def build_payload():
    widths = list(range(7, 33))+[40, 64, 128, 256]
    return {"schema": 1,
            "theorem": {"minimum_width": 7, "minimum_constructed_gap": "2*w-8",
                        "all_larger_gaps": True, "pair_prefix": "DADADD",
                        "all_width_emptiness_obstruction": True},
            "walks": [return_walk(width, loops) for width in widths for loops in (0, 1, 3)],
            "finite_depth_cycle": finite_depth_cycle(),
            "shortest_shadow_returns_in_saved_graphs": shortest_shadow_returns(),
            "resource_scope": {"sample_widths": widths, "sample_inserted_loops": [0, 1, 3],
                               "finite_depth_probe_width": 19, "finite_depth_probe_gap_cap": 8,
                               "prior_saved_graph_used_without_extension": True,
                               "new_candidate_or_width_search": False},
            "scope": "All-width nonemptiness of the arbitrary-carry exterior return model. Escaping return times do not establish a recurrent compatible infinite trajectory or a Lychrel number."}


def main():
    payload = build_payload()
    files = ["lychrelf/binary_buffer_return.py", "scripts/certify_binary_buffer_return.py",
             "scripts/validate_binary_buffer_return.py", "tests/test_binary_buffer_return.py",
             "docs/binary-buffer-return.md", "lychrelf/binary_zero_buffer.py",
             "lychrelf/exterior_block_lift.py", "docs/binary-zero-buffer-barrier.md",
             "docs/binary-three-cluster-normal-form.md",
             "results/binary_zero_buffer_certificate.json",
             "scripts/validate_binary_zero_buffer.py",
             "results/binary_three_cluster_product_probe.json.gz"]
    payload["source_sha256"] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in files}
    path = ROOT/"results/binary_buffer_return_certificate.json"
    path.write_text(json.dumps(payload, indent=2)+"\n")
    print(json.dumps({"output": str(path), "return_walks": len(payload["walks"]),
                      "finite_depth_discovery": payload["finite_depth_cycle"]["bounded_discovery"]}))


if __name__ == "__main__":
    main()
