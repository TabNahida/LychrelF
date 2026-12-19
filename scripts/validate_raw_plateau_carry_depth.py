"""Independently reconstruct every stored raw plateau critical-prefix edge.

The oracle below imports no image-language transition or graph builder.
It solves the two additions' paired column equations by enumerating carry
bits, including the unsaturated first pair and the delayed input digit.
"""

from collections import deque
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.raw_plateau_images import one_predecessor_family
from validate_short_absorption_cores import reference_step


class Oracle:
    def __init__(self, base):
        self.base = base

    def high_options(self, low, state):
        if state is None:
            return (0, 1) if low == 1 else ()
        left, right = state[:2]
        return tuple(sorted({low - left - self.base * right + R + self.base * L
                             for L in (0, 1) for R in (0, 1)
                             if 0 <= low - left + self.base * L <= 2 * self.base - 2
                             and 0 <= low - left - self.base * right + R + self.base * L < self.base}))

    def second_pair(self, low, high, left, right):
        answers = []
        for L in (0, 1):
            total = low - left + self.base * L
            if not 0 <= total <= 2 * self.base - 2:
                continue
            for R in (0, 1):
                if high == total + R - self.base * right:
                    answers.append((L, R, total))
        assert len(answers) <= 1
        return answers[0] if answers else None

    @lru_cache(None)
    def step(self, depth, low, high, state):
        if state is None:
            if low != 1:
                return None
            state = (1, 0, 4 if depth == 1 else frozenset({None}))
        left, right, subset = state
        second = self.second_pair(low, high, left, right)
        if second is None:
            return None
        next_left, next_right, total = second
        if depth == 1:
            mask = 0
            for cL in (0, 1):
                for cR in (0, 1):
                    if not subset & (1 << (2 * cL + cR)):
                        continue
                    for L in (0, 1):
                        for R in (0, 1):
                            doubled = 2 * (self.base - 1) - cL - R + self.base * (L + cR) - total
                            if doubled % 2:
                                continue
                            pair = doubled // 2
                            t_low, t_high = pair + cL - self.base * L, pair + R - self.base * cR
                            if (0 <= pair <= 2 * self.base - 2 and 0 <= t_low < self.base
                                    and 0 <= t_high < self.base):
                                mask |= 1 << (2 * L + R)
            return (next_left, next_right, mask) if mask else None
        targets = frozenset(target for source in subset
                            for target in self.raw_next(depth - 1, total, source))
        return (next_left, next_right, targets) if targets else None

    @lru_cache(None)
    def raw_next(self, predecessor_depth, total, source):
        targets = set()
        if source is None:
            for digit in range(self.base):
                left, z_low = divmod(digit + self.base - 1, self.base)
                for right in (0, 1):
                    z_high = digit + right - 1
                    if 0 <= z_high < self.base and z_low + z_high == total:
                        targets.add((digit, left, right, None))
            return frozenset(targets)
        delayed, left, right, input_state = source
        for high in self.high_options(delayed, input_state):
            following = self.step(predecessor_depth, delayed, high, input_state)
            if following is None:
                continue
            for L in (0, 1):
                for R in (0, 1):
                    doubled = total - left - R + self.base * (L + right)
                    if doubled % 2:
                        continue
                    pair = doubled // 2
                    low = pair - high
                    z_low, z_high = pair + left - self.base * L, pair + R - self.base * right
                    if 0 <= low < self.base and 0 <= z_low < self.base and 0 <= z_high < self.base:
                        targets.add((low, L, R, following))
        return frozenset(targets)


def decode_nodes(encoded):
    values, seen = [], set()
    for record in encoded:
        assert isinstance(record, list) and record
        if record[0] == "n":
            assert len(record) == 1
            value = None
        elif record[0] == "i":
            assert len(record) == 2 and type(record[1]) is int
            value = record[1]
        else:
            assert len(record) == 2 and record[0] in ("t", "s") and isinstance(record[1], list)
            ids = record[1]
            assert all(type(i) is int and 0 <= i < len(values) for i in ids)
            if record[0] == "s":
                assert ids == sorted(set(ids))
                value = frozenset(values[i] for i in ids)
            else:
                value = tuple(values[i] for i in ids)
        assert value not in seen, "interned values must be unique"
        values.append(value)
        seen.add(value)
    return values


def longest_path_from_initial(edges, initial):
    """Use independent depth-first cycle detection and suffix-length DP."""
    color, order = {}, []
    for start in initial:
        if color.get(start) == 2:
            continue
        color[start] = 1
        stack = [(start, iter(edge[2] for edge in edges[start]))]
        while stack:
            source, iterator = stack[-1]
            target = next(iterator, None)
            if target is None:
                color[source] = 2
                order.append(source)
                stack.pop()
            elif color.get(target) == 1:
                return False, None
            elif color.get(target) != 2:
                color[target] = 1
                stack.append((target, iter(edge[2] for edge in edges[target])))
    lengths = {}
    for source in order:
        lengths[source] = max((lengths[edge[2]] + 1 for edge in edges[source]), default=0)
    return True, max((lengths[source] for source in initial), default=0)


def audit_graph(graph, nodes):
    summary = graph["summary"]
    assert summary["complete"] and summary["stop_reason"] is None
    base, depth = summary["base"], summary["raw_predecessor_depth"]
    assert type(base) is int and base >= 6 and type(depth) is int and depth >= 1
    oracle = Oracle(base)
    assert all(type(i) is int and 0 <= i < len(nodes) for i in graph["state_nodes"])
    states = [nodes[i] for i in graph["state_nodes"]]
    index = {state: i for i, state in enumerate(states)}
    assert len(index) == len(states) == summary["states"] == summary["expanded_states"]
    edges, initial = graph["edges"], graph["initial_states"]
    assert len(edges) == len(states) and len(initial) == len(set(initial))
    outer = oracle.step(depth, 1, 1, None)
    expected_initial = set()
    if outer is not None:
        for high in oracle.high_options(base - 4, outer):
            target = oracle.step(depth, base - 4, high, outer)
            if target is not None:
                expected_initial.add(index[(high, target)])
    assert set(initial) == expected_initial
    for source, (previous_high, state) in enumerate(states):
        low, expected = base - 1 - previous_high, set()
        for high in oracle.high_options(low, state):
            following = oracle.step(depth, low, high, state)
            if following is not None:
                expected.add((low, high, index[(high, following)]))
        actual = {tuple(edge) for edge in edges[source]}
        assert len(actual) == len(edges[source]) and actual == expected
    reached, pending = set(initial), deque(initial)
    while pending:
        for _, _, target in edges[pending.popleft()]:
            if target not in reached:
                reached.add(target)
                pending.append(target)
    assert reached == set(range(len(states)))
    acyclic, maximum = longest_path_from_initial(edges, initial)
    assert summary["acyclic"] == acyclic
    assert summary["maximum_critical_edges"] == maximum
    assert summary["first_decisive_inner_depth_bound"] == (maximum + 1 if acyclic else None)
    edge_count = sum(map(len, edges))
    assert edge_count == summary["edges"]
    return {"base": base, "raw_predecessor_depth": depth,
            "states_reconstructed": len(states), "edges_reconstructed": edge_count,
            "acyclic": acyclic, "maximum_critical_edges": maximum,
            "inner_decision_depth_bound": maximum + 1 if acyclic else None}


def audit_explicit_family():
    checked = 0
    for base in range(6, 41, 2):
        for repetitions in range(10):
            for drive in (0, 1):
                predecessor, current = one_predecessor_family(base, repetitions, drive)
                assert reference_step(predecessor, base) == (current, 0)
                assert predecessor[0] == current[0] == 1 and len(current) == len(predecessor) + 1
                compressed = current[1:]
                assert (compressed[0], compressed[-1]) == (base - 4, 1)
                sums = [compressed[i] + compressed[-1 - i] for i in range((len(compressed) + 1) // 2)]
                decisive = next(i for i in range(1, len(sums)) if sums[i] != base - 1)
                assert decisive == 2 * repetitions + 1
                assert int(sums[decisive] >= base) == drive
                carry, boundaries = 1, [1]
                for low, high in zip(compressed, reversed(compressed)):
                    carry = (low + high + carry) // base
                    boundaries.append(carry)
                assert boundaries[-1] == 0 and boundaries[-2] == drive
                checked += 1
    for base in (14, 1634):
        assert reference_step([1, 0], base) == ([1, 2, 0], 0)
    return {"one_raw_predecessor_examples": checked,
            "bases_even_inclusive": [6, 40], "repetition_counts_inclusive": [0, 9],
            "both_drives_checked": True, "seed_021_exact_predecessors_checked": [14, 1634]}


def main():
    certificate_path = ROOT / "results/raw_plateau_carry_depth_certificates.json.gz"
    certificate = json.loads(gzip.decompress(certificate_path.read_bytes()))
    assert certificate["schema"] == 1
    assert certificate["encoding"] == "topological-interned-tuples-and-frozensets-v1"
    nodes = decode_nodes(certificate["nodes"])
    rows = [audit_graph(graph, nodes) for graph in certificate["graphs"]]
    summary = json.loads((ROOT / "results/raw_plateau_carry_depth.json").read_text())
    assert summary["status"] == "complete_critical_prefix_graphs"
    for source, digest in summary["sources_sha256"].items():
        assert sha256((ROOT / source).read_bytes()).hexdigest() == digest
    assert summary["certificate_sha256"] == sha256(certificate_path.read_bytes()).hexdigest()
    assert summary["interned_state_nodes"] == len(nodes)
    assert summary["graphs"] == [graph["summary"] for graph in certificate["graphs"]]
    primary = next(row for row in rows if row["base"] == 1634 and row["raw_predecessor_depth"] == 6)
    assert primary["states_reconstructed"] == 72 and primary["edges_reconstructed"] == 70
    assert primary["acyclic"] and primary["maximum_critical_edges"] == 12
    assert summary["base1634_depth6"] == next(graph["summary"] for graph in certificate["graphs"]
                                              if graph["summary"]["base"] == 1634
                                              and graph["summary"]["raw_predecessor_depth"] == 6)
    assert {(r["base"], r["raw_predecessor_depth"]) for r in rows} == {
        (base, depth) for base in (14, 1634) for depth in range(1, 7)}
    family = audit_explicit_family()
    for example in summary["one_predecessor_family"]["examples"]:
        base, repetitions, drive = example["base"], example["repetitions"], example["drive"]
        predecessor, current = one_predecessor_family(base, repetitions, drive)
        assert predecessor == example["predecessor_least_first"]
        assert current == example["current_least_first"]
        assert reference_step(predecessor, base) == (current, 0)
        assert example["first_decisive_inner_depth"] == 2 * repetitions + 1
    family["saved_family_examples_rechecked"] = len(summary["one_predecessor_family"]["examples"])
    scalar_path = ROOT / "results/raw_plateau_image_review.json"
    scalar = json.loads(scalar_path.read_text())
    assert scalar["status"] == "independent_scalar_raw_plateau_image_membership_verified"
    for source, digest in scalar["sources_sha256"].items():
        assert sha256((ROOT / source).read_bytes()).hexdigest() == digest
    prior = json.loads((ROOT / "results/reachable_plateau_carry_validation.json").read_text())
    assert prior["status"] == "reachable_plateau_carry_audit_passed"
    for source, digest in prior["source_sha256"].items():
        assert sha256((ROOT / source).read_bytes()).hexdigest() == digest
    saved = json.loads(gzip.decompress((ROOT / "results/reachable_plateau_carries.json.gz").read_bytes()))
    existing = next(row for row in saved["rows"] if row["summary"]["base"] == 1634)
    records = existing["records"]
    assert len(records) == summary["base1634_existing_map_cap"] == 8190
    assert [r["step"] for r in records] == list(range(8190)) and all(r["continues"] for r in records)
    stable = [r for r in records if (r["a"], r["e"]) == (1630, 1)]
    assert len(stable) == existing["summary"]["stable_steps"] == 4546
    assert min(r["step"] for r in stable) >= 5
    assert summary["trajectory_steps_added"] == 0
    applicability = {"previously_validated_base": 1634, "existing_map_cap": 8190,
                     "stable_input_records_covered": len(stable),
                     "earliest_covered_input_step": min(r["step"] for r in stable),
                     "trajectory_steps_recomputed_or_added": 0,
                     "reason": "The exact extra predecessor 01 -> 021 plus t>=5 supplies six consecutive raw predecessors; the saved validated prefix stays on the last-digit-one plateau."}
    sources = ("results/raw_plateau_carry_depth_certificates.json.gz",
               "results/raw_plateau_carry_depth.json", "lychrelf/raw_plateau_images.py",
               "lychrelf/repeated_core_images.py", "lychrelf/core_exact_image.py",
               "lychrelf/core_image_language.py", "scripts/probe_raw_plateau_carry_depth.py",
               "scripts/validate_raw_plateau_carry_depth.py", "scripts/validate_short_absorption_cores.py",
               "scripts/review_raw_plateau_images.py", "results/raw_plateau_image_review.json",
               "results/reachable_plateau_carries.json", "results/reachable_plateau_carries.json.gz",
               "results/reachable_plateau_carry_validation.json")
    report = {"status": "independent_raw_plateau_prefix_graphs_and_depth_bounds_verified",
              "scope": "Every state and edge of twelve complete finite graphs is independently reconstructed. Their prefix-depth bounds apply at all word lengths in the stated raw predecessor classes. Finite scalar and family checks are separately identified.",
              "sources_sha256": {path: sha256((ROOT / path).read_bytes()).hexdigest() for path in sources},
              "interned_nodes_checked": len(nodes), "graphs": rows,
              "explicit_family_checks": family,
              "saved_prefix_applicability": applicability,
              "separate_scalar_membership_checks": scalar["low_one_targets_checked"]}
    (ROOT / "results/raw_plateau_carry_depth_validation.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"graphs": rows, "family_checks": family,
                      "separate_scalar_membership_checks": scalar["low_one_targets_checked"]}))


if __name__ == "__main__":
    main()
