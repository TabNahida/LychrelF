"""Package the exact seed selector, critical frontier, and a P_12 witness.

No frozen artifact writer is invoked. The saved SAT chain is read from the
exploration record. --rediscover-witness makes one capped optional SMT call.
"""

from collections import deque
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.raw_plateau_acceptance import PrunedRawPlateauImage
from lychrelf.raw_plateau_completion import completion_problem
from lychrelf.raw_plateau_history import accepted_centers, possible_center_digits, seed_residue, two_digit_seed_control
from probe_raw_plateau_completion import bounded_query
from validate_raw_plateau_carry_depth import decode_nodes


GRAPH_PATH = "results/raw_plateau_acceptance_certificates.json.gz"
EXPLORATION_PATH = "results/raw_plateau_history_exploration.json"


def load_frontier():
    certificate = json.loads(gzip.decompress((ROOT/GRAPH_PATH).read_bytes()))
    nodes = decode_nodes(certificate["nodes"])
    graph = next(row for row in certificate["graphs"]
                 if (row["summary"]["base"], row["summary"]["raw_predecessor_depth"]) == (1634, 11))
    states = [nodes[index] for index in graph["state_nodes"]]
    paths = {i: [(1, 1), (1630, states[i][0])] for i in graph["initial_states"]}
    queue = deque(paths)
    while queue:
        source = queue.popleft()
        for low, high, target in graph["edges"][source]:
            assert target not in paths  # The saved graph is a two-root forest.
            paths[target] = paths[source] + [(low, high)]
            queue.append(target)
    longest = max(len(path)-2 for path in paths.values())
    assert longest == 7
    return graph, states, paths, [i for i, path in paths.items() if len(path)-2 == longest]


def critical_frontier_audit():
    graph, states, paths, frontier = load_frontier()
    language, rows = PrunedRawPlateauImage(1634, 11), []
    for index in sorted(frontier):
        previous, state = states[index]
        centers = accepted_centers(language, state)
        # A direct all-digit control checks the compact candidate equation
        # at each original frontier state, for both output-center parities.
        assert centers == [digit for digit in [None, *range(1634)] if language.center(digit, state)]
        pairs, accepting_next_centers, candidates = [], [], 0
        for low in range(1634):
            for high in language.high_options(low, state):
                candidates += 1
                target = language.step(low, high, state)
                if target is None:
                    continue
                pairs.append([low, high])
                accepted = accepted_centers(language, target)
                if accepted:
                    accepting_next_centers.append({"pair": [low, high], "centers": accepted})
        rows.append({"state_id": index, "critical_edges": len(paths[index])-2,
                     "outer_pairs": [list(pair) for pair in paths[index]], "previous_high": previous,
                     "accepted_centers": centers, "candidate_pair_transitions_checked": candidates,
                     "surviving_pairs": pairs, "accepted_centers_after_one_pair": accepting_next_centers})
    assert [row["state_id"] for row in rows] == list(range(36, 42))
    assert all(not row["accepted_centers"] and not row["accepted_centers_after_one_pair"] for row in rows)
    live = [row for row in rows if row["surviving_pairs"]]
    assert len(live) == 1 and live[0]["state_id"] == 38 and live[0]["previous_high"] == 2
    assert live[0]["surviving_pairs"] == [[low, high] for low in range(33, 851) for high in (low, low+1)]
    return {"base": 1634, "raw_predecessor_depth": 11,
            "existing_all_drive_depth_bound": 8, "positive_drive_depth_bound": 7,
            "depth_eight_drive_if_any": 0, "depth_eight_minimum_word_width": 22,
            "frontier_states_checked": len(rows), "surviving_pair_transitions": 1636,
            "scope": "Complete exact necessary exits from the six saved deepest critical states; surviving states are not assumed coaccessible.",
            "rows": rows}


def main():
    exploration = json.loads((ROOT/EXPLORATION_PATH).read_text())
    witness = exploration["stronger_history_queries"][0]
    parameters = {"base": witness["base"], "predecessor_depth": witness["raw_predecessor_depth"],
                  "input_width": witness["input_width"], "decision_depth": witness["decision_depth"],
                  "drive": witness["drive_requested"], "fixed_digits": witness["fixed_final_digits"],
                  "timeout_ms": witness["solver_timeout_ms"]}
    if sys.argv[1:] == ["--rediscover-witness"]:
        result = bounded_query(parameters, process_cap_seconds=11)
        print(json.dumps(result))
        return
    if sys.argv[1:]:
        raise SystemExit("no arguments or --rediscover-witness expected")
    assert witness["status"] == "sat" and witness["raw_predecessor_depth"] == 12
    problem = completion_problem(**parameters)
    assert sha256(problem["smt2"].encode()).hexdigest() == witness["formula_sha256"]
    formula_path = "results/raw_plateau_history_P12.smt2"
    (ROOT/formula_path).write_text(problem["smt2"])
    frontier = critical_frontier_audit()
    control = two_digit_seed_control()
    old = json.loads((ROOT/"results/raw_plateau_completion.json").read_text())
    comparisons = []
    for item in [*old["witnesses"], witness]:
        word = item["chain_least_first"][-1]
        comparisons.append({"predecessor_depth": item["raw_predecessor_depth"], "word_width": len(word),
                            "drive": item["drive_requested"], "actual_residue_mod_1633": sum(word[1:]) % 1633,
                            "required_021_residue_mod_1633": seed_residue(1634, len(word))})
    sources = ("lychrelf/raw_plateau_history.py", "scripts/probe_raw_plateau_history.py",
               "lychrelf/raw_plateau_completion.py", "lychrelf/raw_plateau_acceptance.py",
               "lychrelf/raw_plateau_images.py", "lychrelf/repeated_core_images.py",
               "scripts/validate_raw_plateau_carry_depth.py", "docs/raw-plateau-history.md",
               GRAPH_PATH, EXPLORATION_PATH, formula_path, "results/raw_plateau_completion.json")
    report = {"status": "exact_seed_selector_P12_witness_and_positive_drive_frontier_certified",
              "digit_order": "least_significant_first_fixed_width",
              "source_and_artifact_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources},
              "frontier": frontier, "P12_witness": witness, "residue_comparisons": comparisons,
              "two_digit_seed_control": control,
              "maximal_history_selector": {"even_bases_minimum": 4, "minimum_word_width": 3,
                  "required_history_depth": "word_width - 2", "maximum_possible_ancestor_digits": "base / 2",
                  "seed_residue": "2*(4^(word_width-2)-1)/3 modulo (base-1)",
                  "scope": "Exact 021 selection conditional on maximal raw-image membership; residue alone is not a membership test."},
              "base1634_existing_021_map_cap": 8190, "base1634_021_maps_beyond_saved_prefix": 0,
              "seed_control_021_maximum_saved_step_replayed": 31}
    (ROOT/"results/raw_plateau_history.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "positive_drive_depth_bound": 7,
                      "P12_witness_width": witness["output_width"],
                      "two_digit_control_maps": control["continuing_maps_examined"]}))


if __name__ == "__main__":
    main()
