"""Independently replay every completed mixed-cycle layer and exact domain.

No producer, production Affine/Domain, or production graph routine is
imported. Fraction arithmetic comes from the earlier independent scalar
checker; elementary cycles are reconstructed with an explicit stack.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import gzip
import json
from pathlib import Path

from validate_base2906_carry_structure import add, affine, edge, record, restrict, saved_domain, scale

ROOT = Path(__file__).resolve().parents[1]


def state_key(raw):
    return tuple(raw["low_digit"]), tuple(raw["high_image_digit"]), tuple(raw["carries"])


def odd_center(state, domain):
    p, t, bits = state
    middle = add(scale(2, affine(t)), (F(-bits[5]), F(bits[4])))
    center = add(scale(2, middle), scale(-1, affine(p)), (F(-bits[7]), F(bits[6])))
    accepted = None
    if bits[0] == bits[1] and bits[2] == bits[3]:
        accepted = restrict(domain, [middle], center)
    return center, accepted


def check_edge_case(item):
    state, domain, nxt = state_key(item["source_state"]), saved_domain(item["source_domain"]), tuple(item["next_carries"])
    p, t, old = state
    digits = edge(affine(p), affine(t), old, nxt)
    td = restrict(domain, list(digits.values()))
    key = state, domain, nxt
    if td is None:
        assert "failure" in item and "output" not in item
        assert record(digits[item["failure"]["failed_expression"]]) == item["failure"]["affine_expression"]
        return key, None
    assert "output" in item and "failure" not in item
    out = item["output"]
    target = tuple(record(digits["low_core_digit"])), tuple(record(digits["f_high"])), nxt
    assert state_key(out["state"]) == target
    assert saved_domain(out["domain"]) == td
    assert out["low"] == list(target[0]) and out["high"] == record(digits["high_core_digit"])
    even = None
    if (nxt[:2] == (old[1], old[0]) and nxt[2:4] == (old[3], old[2])
            and nxt[4] == nxt[5] and nxt[6] == nxt[7]):
        even = restrict(td, [], add(digits["low_core_digit"], scale(-1, digits["high_core_digit"])))
    assert even == (saved_domain(out["even_domain"]) if out["even_domain"] else None)
    return key, (target, td, even)


def reconstruct_inventory(report, source):
    graph, original_anchors = defaultdict(set), {}
    for ri, row in enumerate(source["accepting_paths"]):
        path = tuple(tuple(state["carries"]) for state in row["symbolic_state_path"])
        for old, nxt in zip(path, path[1:]):
            graph[old].add(nxt)
            graph[nxt]
        for depth in range(len(path)-(row["center_parity"] == "even")):
            original_anchors[path[:depth+1], path[depth+1:], row["center_parity"]] = ri, depth
    bits = lambda word: "".join(map(str, word))
    assert report["catalogue"]["source_paths"] == len(source["accepting_paths"])
    assert report["catalogue"]["vertices"] == list(map(bits, sorted(graph)))
    assert report["catalogue"]["edges"] == [[bits(old), bits(nxt)]
        for old in sorted(graph) for nxt in sorted(graph[old])]
    found = []
    for first in graph:
        stack = [(first, (first,))]
        while stack:
            vertex, path = stack.pop()
            for nxt in graph[vertex]:
                if nxt == first:
                    found.append(path)
                elif nxt > first and nxt not in path:
                    stack.append((nxt, path+(nxt,)))
    cycles = [tuple(tuple(map(int, w)) for w in cycle)
              for cycle in report["catalogue"]["simple_cycles"]]
    assert len(cycles) == len(set(cycles)) == len(found) == 1024
    assert set(cycles) == set(found)
    prefixes = sorted({key[0] for key in original_anchors})
    assert report["prefixes"] == [list(map(bits, prefix)) for prefix in prefixes]
    prefix_ids = {prefix: pid for pid, prefix in enumerate(prefixes)}
    expected_anchors, by_prefix = [], defaultdict(list)
    for (prefix, suffix, parity), (ri, depth) in sorted(original_anchors.items()):
        aid, pid = len(expected_anchors), prefix_ids[prefix]
        expected_anchors.append({"prefix_id": pid, "suffix": list(map(bits, suffix)),
                                 "parity": parity, "source_row": ri, "insertion_depth": depth})
        by_prefix[pid].append((aid, suffix, parity))
    assert report["anchors"] == expected_anchors
    rooted = defaultdict(list)
    for ci, cycle in enumerate(cycles):
        for offset, vertex in enumerate(cycle):
            traversal = cycle[offset+1:]+cycle[:offset+1]
            rooted[vertex].append((ci, traversal))
    return prefixes, by_prefix, rooted


def check_order_witness(report):
    saved = report["order_dependence_witness"]
    assert saved["root"] == "00110011"
    assert saved["cycle_indices"] == {"A": 971, "B": 894}
    assert saved["coordinate_order"] == ["p", "t", "b", "1"]
    root = tuple(map(int, saved["root"]))
    matrices = {}
    for label, ids in (("A", (971,)), ("B", (894,)), ("AB", (971, 894)), ("BA", (894, 971))):
        images = []
        for p0, t0 in ((0, 0), (1, 0), (0, 1)):
            p, t, old = (F(0), F(p0)), (F(0), F(t0)), root
            for ci in ids:
                cycle = [tuple(map(int, word)) for word in report["catalogue"]["simple_cycles"][ci]]
                offset = cycle.index(root)
                for nxt in cycle[offset+1:]+cycle[:offset+1]:
                    digits = edge(p, t, old, nxt)
                    p, t, old = digits["low_core_digit"], digits["f_high"], nxt
            images.append((p, t))
        matrix = []
        for coordinate in (0, 1):
            constant, from_p, from_t = (image[coordinate] for image in images)
            assert from_p[0] == from_t[0] == constant[0]
            matrix.append([from_p[1]-constant[1], from_t[1]-constant[1], *constant])
        assert [[str(value) for value in row] for row in matrix] == saved["maps"][label]
        matrices[label] = matrix
    difference = [[a-b for a, b in zip(x, y)] for x, y in zip(matrices["AB"], matrices["BA"])]
    assert [list(map(str, row)) for row in difference] == saved["AB_minus_BA"]
    assert difference == [[0, 0, F(8924, 16384), F(-32339, 16384)],
                          [0, 0, F(1228, 8192), F(-27583, 8192)]]
    assert saved["simultaneous_zero_resultant"] == 8924*27583-1228*32339 == 206438400


def replay(report, audit, source):
    checked, successful = {}, 0
    for item in audit["edge_cases"]:
        key, result = check_edge_case(item)
        assert key not in checked
        checked[key] = result
        successful += result is not None
    prefixes, by_prefix, rooted = reconstruct_inventory(report, source)
    check_order_witness(report)
    used = set()

    @lru_cache(None)
    def walk(state, domain, word):
        last = None
        for nxt in word:
            key = state, domain, nxt
            assert key in checked, "A required edge query is missing"
            used.add(key)
            last = checked[key]
            if last is None:
                return None
            state, domain = last[:2]
        return state, domain, last[2] if last else None

    starts = {
        (0, 1, 1, 0, 0, 1, 1, 0): ((0, 0, 1), (1, -1, 1)),
        (1, 1, 1, 0, 0, 1, 1, 0): ((1, 0, 2), (1, -1, 1)),
        (1, 0, 0, 0, 1, 1, 1, 0): ((1, 2, 4), (1, -2, 2)),
        (1, 0, 0, 1, 1, 1, 1, 0): ((1, 2, 4), (1, 0, 2)),
    }
    frontier, controls = {}, []
    for pid, prefix in enumerate(prefixes):
        p, t = starts[prefix[0]]
        state, domain, _ = walk((p, t, prefix[0]), (2, 4, 2, None), prefix[1:])
        frontier[pid] = [(state, domain, ())]
        for aid, suffix, parity in by_prefix[pid]:
            final, fd, even = walk(state, domain, suffix)
            accepted = odd_center(final, fd)[1] if parity == "odd" else even
            assert accepted is not None and accepted[2] == accepted[3]
            base = source["accepting_paths"][report["anchors"][aid]["source_row"]]["base_domain"]["minimum_base"]
            assert accepted[2] == base
            controls.append([aid, base])
    assert controls == audit["zero_insertion_controls"]
    assert len(report["layers"]) == len(audit["layers"])
    observed_layers, acceptance = [], []
    total_frontiers, total_suffix_checks = 0, 0
    for depth, (layer, saved_layer) in enumerate(zip(report["layers"], audit["layers"]), 1):
        following, reconstructed, suffix_checks = {}, {}, []
        counts = Counter()
        for pid, records in sorted(frontier.items()):
            out = []
            for state, domain, sequence in records:
                for ci, loop in rooted[prefixes[pid][-1]]:
                    output = walk(state, domain, loop)
                    if output is None:
                        continue
                    target, td, _ = output
                    word = sequence+(ci,)
                    key = pid, word
                    assert key not in reconstructed
                    reconstructed[key] = target, td
                    out.append((target, td, word))
                    if all(index == word[0] for index in word):
                        continue
                    counts["mixed_prefix_words"] += 1
                    for aid, suffix, parity in by_prefix[pid]:
                        ending = walk(target, td, suffix)
                        center = None
                        if ending is None:
                            reason, accepted = "suffix_digit_or_carry_failure", None
                        else:
                            final, fd, even = ending
                            if parity == "odd":
                                center, accepted = odd_center(final, fd)
                                bits = final[2]
                                reason = ("odd_center_carry_mismatch" if bits[0] != bits[1] or bits[2] != bits[3]
                                          else "odd_center_domain_empty")
                            else:
                                reason, accepted = "even_center_domain_empty", even
                            if accepted is not None:
                                reason = "accepted"
                                acceptance.append((aid, word, accepted))
                        counts[reason] += 1
                        suffix_checks.append({"anchor_id": aid, "cycle_word": list(word), "status": reason,
                                              "center_equation": record(center) if center is not None else None})
            if out:
                following[pid] = out
        actual = {(row["prefix_id"], tuple(row["cycle_word"])):
                  (state_key(row["state"]), saved_domain(row["domain"])) for row in saved_layer["frontier"]}
        assert len(actual) == len(saved_layer["frontier"])
        assert reconstructed == actual, "The saved layer is not the complete feasible frontier"
        assert suffix_checks == saved_layer["suffix_checks"]
        theoretical = sum(len(rooted[prefixes[anchor["prefix_id"]][-1]])**depth
                          -len(rooted[prefixes[anchor["prefix_id"]][-1]]) for anchor in report["anchors"])
        observed = {"cycle_count": depth, "formal_mixed_templates": theoretical,
                    "feasible_prefix_words": len(reconstructed), "mixed_prefix_words": counts["mixed_prefix_words"],
                    "mixed_suffix_checks": len(suffix_checks), "suffix_status_counts": {
                        key: value for key, value in sorted(counts.items()) if key != "mixed_prefix_words"},
                    "distinct_edge_queries_so_far": len(used)}
        assert observed == layer and saved_layer["cycle_count"] == depth
        observed_layers.append(observed)
        frontier = following
        total_frontiers += len(reconstructed)
        total_suffix_checks += len(suffix_checks)
        if depth < len(report["layers"]):
            assert len(reconstructed) <= report["limits"]["frontier_next_layer_cap"]
            assert len(used) <= report["limits"]["edge_next_layer_cap"]
    assert used == set(checked)
    assert not acceptance and report["accepted"] == []
    assert report["status"] == "complete_layers_with_no_mixed_acceptances"
    assert report["distinct_edge_queries"] == len(checked)
    assert report["cached_walk_queries"] == walk.cache_info().misses
    assert report["stop"] == {"reason": "frontier_next_layer_cap", "completed_cycle_count": 7,
                              "observed": 2187, "cap": 2000, "next_cycle_count": 8}
    assert report["limits"] == {"maximum_cycle_count": 8, "frontier_next_layer_cap": 2000,
                                "edge_next_layer_cap": 50000,
                                "cap_check_timing": "after each complete layer; no partial layers retained"}
    assert len(observed_layers) == 7
    return {"status": "independent_mixed_carry_word_validation_passed",
            "source_paths": len(source["accepting_paths"]), "unique_prefixes": len(prefixes),
            "anchors": len(report["anchors"]), "simple_cycles_reconstructed": 1024,
            "symbolic_edges_recomputed": len(checked), "successful_edge_domains": successful,
            "empty_edge_domains": len(checked)-successful,
            "zero_insertion_positive_controls": len(controls),
            "feasible_frontier_records_reconstructed": total_frontiers,
            "mixed_suffix_checks_reconstructed": total_suffix_checks,
            "formal_mixed_templates_excluded": sum(layer["formal_mixed_templates"] for layer in observed_layers),
            "formal_cycle_order_dependence_verified": True,
            "layers": observed_layers, "mixed_acceptances": 0,
            "scope": report["scope"]}


def main():
    path = ROOT/"results/mixed_carry_words.json"
    report = json.loads(path.read_text())
    for name, digest in report["source_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    audit = json.loads(gzip.decompress((ROOT/report["compact_audit"]).read_bytes()))
    source = json.loads((ROOT/"results/parametric_core_layers_width15.json").read_text())
    result = replay(report, audit, source)
    names = sorted(set(report["source_sha256"]) | {
        "results/mixed_carry_words.json", "scripts/validate_base2906_carry_structure.py",
        "tests/test_mixed_carry_words.py"})
    result["source_sha256"] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names}
    (ROOT/"results/mixed_carry_words_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({key: value for key, value in result.items() if key not in ("source_sha256", "layers")}))


if __name__ == "__main__":
    main()
