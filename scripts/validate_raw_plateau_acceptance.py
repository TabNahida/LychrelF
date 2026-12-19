"""Independently audit acceptance-preserving reductions and complete graphs.

The folded pair oracle uses separate carry equations from the earlier
independent validator. Center equations and the recursive obligations
below never call a production recognizer. Scalar comparisons additionally
check the production wrapper against direct integer F chains.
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

from lychrelf.raw_plateau_acceptance import PrunedRawPlateauImage
from lychrelf.raw_plateau_images import contains_digits
from review_raw_plateau_images import digits, scalar_image
from validate_raw_plateau_carry_depth import Oracle, decode_nodes, longest_path_from_initial


EMPTY = object()


class AcceptanceOracle(Oracle):
    @lru_cache(None)
    def center(self, depth, digit, state):
        if state is None:
            return False
        left, right, subset = state
        if depth == 1:
            if digit is None:
                return left == right and bool(subset & 9)
            doubled = digit-left+self.base*right
            if doubled % 2 or not 0 <= doubled <= 2*self.base-2:
                return False
            complement = self.base-1-doubled//2
            for first_left in (0, 1):
                for first_right in (0, 1):
                    if not subset & (1 << (2*first_left+first_right)):
                        continue
                    original_twice = complement-first_left+self.base*first_right
                    if original_twice % 2 == 0 and 0 <= original_twice <= 2*self.base-2:
                        return True
            return False
        if digit is None:
            return left == right and any(
                source is not None and source[1] == source[2]
                and self.center(depth-1, source[0], source[3]) for source in subset)
        for source in subset:
            if source is None:
                continue
            delayed, first_left, first_right, child = source
            for high in self.high_options(delayed, child):
                target = self.step(depth-1, delayed, high, child)
                if target is None or not self.center(depth-1, None, target):
                    continue
                middle = 2*high+first_left-self.base*first_right
                if 0 <= middle < self.base and 2*middle+left-self.base*right == digit:
                    return True
        return False

    @lru_cache(None)
    def reduce(self, depth, state):
        if state is None or depth == 1:
            return state
        left, right, sources = state
        retained = []
        for source in sources:
            if source is None:
                retained.append(None)
                continue
            low, a, c, child = source
            reduced_child = self.reduce(depth-1, child)
            if reduced_child is EMPTY:
                continue
            accepts_single = self.center(depth-1, low, reduced_child)
            possible_pair = False
            if not accepts_single:
                for high in self.high_options(low, reduced_child):
                    following = self.step(depth-1, low, high, reduced_child)
                    if following is not None and self.reduce(depth-1, following) is not EMPTY:
                        possible_pair = True
                        break
            if accepts_single or possible_pair:
                retained.append((low, a, c, reduced_child))
        return (left, right, frozenset(retained)) if retained else EMPTY

    def pruned_step(self, depth, low, high, state):
        following = self.step(depth, low, high, state)
        if following is None:
            return None
        reduced = self.reduce(depth, following)
        return None if reduced is EMPTY else reduced

    def contains(self, depth, word):
        state = None
        for i in range(len(word)//2):
            state = self.pruned_step(depth, word[i], word[-1-i], state)
            if state is None:
                return False
        return self.center(depth, word[len(word)//2] if len(word) % 2 else None, state)


def audit_graph(graph, nodes):
    summary = graph["summary"]
    assert summary["complete"] and summary["stop_reason"] is None
    base, depth = summary["base"], summary["raw_predecessor_depth"]
    assert type(base) is int and base >= 6 and type(depth) is int and depth >= 1
    reductions_before = AcceptanceOracle.reduce.cache_info().currsize
    oracle = AcceptanceOracle(base)
    assert all(type(i) is int and 0 <= i < len(nodes) for i in graph["state_nodes"])
    states = [nodes[i] for i in graph["state_nodes"]]
    index = {state: i for i, state in enumerate(states)}
    assert len(index) == len(states) == summary["states"] == summary["expanded_states"]
    edges, initial = graph["edges"], graph["initial_states"]
    assert len(edges) == len(states) and len(initial) == len(set(initial))
    assert all(type(i) is int and 0 <= i < len(states) for i in initial)
    initial_states = set()
    outer = oracle.pruned_step(depth, 1, 1, None)
    if outer is not None:
        for high in oracle.high_options(base-4, outer):
            following = oracle.pruned_step(depth, base-4, high, outer)
            if following is not None:
                initial_states.add(index[(high, following)])
    assert set(initial) == initial_states
    for i, (previous_high, state) in enumerate(states):
        assert 0 <= previous_high < base
        low, expected = base-1-previous_high, set()
        for high in oracle.high_options(low, state):
            following = oracle.pruned_step(depth, low, high, state)
            if following is not None:
                expected.add((low, high, index[(high, following)]))
        actual = {tuple(edge) for edge in edges[i]}
        assert len(actual) == len(edges[i]) and actual == expected
    reached, queue = set(initial), deque(initial)
    while queue:
        for _, _, target in edges[queue.popleft()]:
            if target not in reached:
                reached.add(target)
                queue.append(target)
    assert reached == set(range(len(states)))
    acyclic, maximum = longest_path_from_initial(edges, initial)
    assert summary["acyclic"] == acyclic
    assert summary["maximum_critical_edges"] == maximum
    assert summary["first_decisive_inner_depth_bound"] == (maximum+1 if acyclic else None)
    edge_count = sum(map(len, edges))
    assert summary["edges"] == edge_count
    return {"base": base, "raw_predecessor_depth": depth,
            "states_reconstructed": len(states), "edges_reconstructed": edge_count,
            "acyclic": acyclic, "maximum_critical_edges": maximum,
            "first_noncritical_depth_bound": maximum+1 if acyclic else None,
            "independent_reduction_queries": oracle.reduce.cache_info().currsize-reductions_before}


def scalar_membership_checks():
    rows, targets = [], 0
    for base in (3, 6):
        for depth in (1, 2, 3, 4):
            oracle, production = AcceptanceOracle(base), PrunedRawPlateauImage(base, depth)
            for width in range(2, 7):
                expected, input_width = set(), width-depth
                if input_width > 0:
                    for start in range(1, base**input_width, base):
                        value = start
                        for phase in range(depth):
                            value = scalar_image(value, base, input_width+phase)
                            if value is None or value % base != 1:
                                break
                        else:
                            expected.add(value)
                for value in range(1, base**width, base):
                    word = digits(value, base, width)
                    independent = oracle.contains(depth, word)
                    assert independent == (value in expected)
                    assert contains_digits(production, word) == independent
                    targets += 1
                rows.append({"base": base, "depth": depth, "output_width": width,
                             "targets_checked": base**(width-1), "accepted": len(expected)})
    return {"scalar_targets_checked": targets, "rows": rows}


def main():
    certificate_path = ROOT/"results/raw_plateau_acceptance_certificates.json.gz"
    certificate = json.loads(gzip.decompress(certificate_path.read_bytes()))
    assert certificate["schema"] == 1
    assert certificate["encoding"] == "topological-interned-tuples-and-frozensets-v1"
    assert certificate["recognizer"] == "raw-plateau-delayed-branch-pruning-v1"
    nodes = decode_nodes(certificate["nodes"])
    rows = [audit_graph(graph, nodes) for graph in certificate["graphs"]]
    assert {(r["base"], r["raw_predecessor_depth"]) for r in rows} == {(14, 6), (1634, 6), (1634, 11)}
    summary = json.loads((ROOT/"results/raw_plateau_acceptance.json").read_text())
    assert summary["status"] == "complete_pruned_critical_graphs"
    assert summary["certificate"] == str(certificate_path.relative_to(ROOT))
    assert summary["certificate_sha256"] == sha256(certificate_path.read_bytes()).hexdigest()
    assert summary["interned_nodes"] == len(nodes)
    for path, digest in summary["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == digest
    for saved, graph in zip(summary["graphs"], certificate["graphs"]):
        assert all(saved[key] == value for key, value in graph["summary"].items())
    six = next(row for row in rows if (row["base"], row["raw_predecessor_depth"]) == (1634, 6))
    eleven = next(row for row in rows if (row["base"], row["raw_predecessor_depth"]) == (1634, 11))
    assert (six["states_reconstructed"], six["edges_reconstructed"], six["maximum_critical_edges"]) == (52, 50, 9)
    assert (eleven["states_reconstructed"], eleven["edges_reconstructed"], eleven["maximum_critical_edges"]) == (42, 40, 7)
    assert summary["base1634_six_image_bound"] == six["first_noncritical_depth_bound"] == 10
    assert summary["base1634_eleven_image_bound"] == eleven["first_noncritical_depth_bound"] == 8
    assert summary["base1634_all_critical_compressed_width_bound"] == 2*six["maximum_critical_edges"]+4 == 22
    assert summary["base1634_eleven_image_all_critical_compressed_width_bound"] == 2*eleven["maximum_critical_edges"]+4 == 18
    scalar = scalar_membership_checks()
    prior = json.loads((ROOT/"results/raw_plateau_carry_depth_validation.json").read_text())
    assert prior["status"] == "independent_raw_plateau_prefix_graphs_and_depth_bounds_verified"
    for path, digest in prior["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == digest
    applicability = prior["saved_prefix_applicability"]
    assert applicability["earliest_covered_input_step"] == 543 >= 10
    assert applicability["stable_input_records_covered"] == 4546
    assert summary["existing_base1634_map_cap"] == applicability["existing_map_cap"] == 8190
    assert summary["trajectory_steps_added"] == 0
    sources = ("lychrelf/raw_plateau_acceptance.py", "lychrelf/raw_plateau_images.py",
               "lychrelf/repeated_core_images.py", "lychrelf/core_exact_image.py",
               "lychrelf/core_image_language.py", "scripts/probe_raw_plateau_acceptance.py",
               "scripts/probe_raw_plateau_carry_depth.py", "scripts/validate_raw_plateau_acceptance.py",
               "scripts/validate_raw_plateau_carry_depth.py", "scripts/review_raw_plateau_images.py",
               "results/raw_plateau_acceptance.json", "results/raw_plateau_acceptance_certificates.json.gz",
               "results/raw_plateau_carry_depth_validation.json")
    report = {"status": "independent_acceptance_pruning_graphs_and_scalar_membership_verified",
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources},
              "interned_nodes_checked": len(nodes), "graphs": rows,
              "scalar_membership": scalar,
              "saved_prefix_applicability": {**applicability,
                                             "six_image_requirement_t_at_least": 5,
                                             "eleven_image_requirement_t_at_least": 10},
              "trajectory_steps_recomputed_or_added": 0,
              "limitations": "Residual states retained by pruning are not proved coaccessible; unsuccessful completion searches do not prove absence of deeper accepted words."}
    (ROOT/"results/raw_plateau_acceptance_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"graphs": rows, "scalar_targets_checked": scalar["scalar_targets_checked"]}))


if __name__ == "__main__":
    main()
