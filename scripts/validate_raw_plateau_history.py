"""Independently verify exact raw-history witnesses, selectors, and frontier.

This uses the independent carry oracle and defining scalar raw map. It does
not call the production frontier generator or a solver, and does not use any
UNSAT/UNKNOWN search result as a theorem.
"""

from collections import deque
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from validate_raw_plateau_carry_depth import decode_nodes
from validate_raw_plateau_acceptance import AcceptanceOracle
from validate_raw_plateau_completion import raw_image, validate_witness


def center_candidates(oracle, depth, state):
    left, right, subset = state
    candidates = {None}
    for source in subset:
        if source is None:
            continue
        delayed, a, c, child = source
        for high in oracle.high_options(delayed, child):
            middle = 2*high + a - oracle.base*c
            output = 2*middle + left - oracle.base*right
            if 0 <= middle < oracle.base and 0 <= output < oracle.base:
                candidates.add(output)
    return [digit for digit in sorted(candidates, key=lambda x: -1 if x is None else x)
            if oracle.center(depth, digit, state)]


def audit_frontier(data):
    certificate = json.loads(gzip.decompress(
        (ROOT/"results/raw_plateau_acceptance_certificates.json.gz").read_bytes()))
    graph = next(row for row in certificate["graphs"]
                 if (row["summary"]["base"], row["summary"]["raw_predecessor_depth"]) == (1634, 11))
    nodes = decode_nodes(certificate["nodes"])
    states = [nodes[index] for index in graph["state_nodes"]]
    distances = {index: 0 for index in graph["initial_states"]}
    queue = deque(distances)
    while queue:
        index = queue.popleft()
        for _, _, following in graph["edges"][index]:
            assert following not in distances
            distances[following] = distances[index] + 1
            queue.append(following)
    deepest = sorted(index for index, distance in distances.items() if distance == max(distances.values()))
    assert deepest == list(range(36, 42)) and max(distances.values()) == 7
    assert [row["state_id"] for row in data["rows"]] == deepest
    oracle, pair_total, targets = AcceptanceOracle(1634), 0, 0
    for row in data["rows"]:
        index, prefix = row["state_id"], row["outer_pairs"]
        previous, state = states[index]
        assert row["critical_edges"] == distances[index] == 7
        assert row["previous_high"] == previous and len(prefix) == 9
        replay = None
        for low, high in prefix:
            replay = oracle.pruned_step(11, low, high, replay)
            assert replay is not None
        assert replay == state and prefix[-1][1] == previous
        full_centers = [digit for digit in [None, *range(1634)] if oracle.center(11, digit, state)]
        assert full_centers == center_candidates(oracle, 11, state) == row["accepted_centers"] == []
        expected, accepted_next, candidates = [], [], 0
        for low in range(1634):
            for high in oracle.high_options(low, state):
                candidates += 1
                following = oracle.pruned_step(11, low, high, state)
                if following is None:
                    continue
                expected.append([low, high])
                centers = center_candidates(oracle, 11, following)
                if centers:
                    accepted_next.append({"pair": [low, high], "centers": centers})
                assert low + previous < 1633
                targets += 1
        assert expected == row["surviving_pairs"]
        assert accepted_next == row["accepted_centers_after_one_pair"] == []
        assert candidates == row["candidate_pair_transitions_checked"]
        pair_total += candidates
        if index == 38:
            assert previous == 2
            assert expected == [[low, high] for low in range(33, 851) for high in (low, low+1)]
        else:
            assert expected == []
    assert targets == data["surviving_pair_transitions"] == 1636
    assert (data["existing_all_drive_depth_bound"], data["positive_drive_depth_bound"],
            data["depth_eight_drive_if_any"], data["depth_eight_minimum_word_width"]) == (8, 7, 0, 22)
    return {"deepest_states_reconstructed": 6, "complete_pair_candidates_checked": pair_total,
            "surviving_pairs_reconstructed": targets, "positive_drive_depth_bound": 7,
            "depth_eight_drive_if_any": 0, "depth_eight_minimum_word_width": 22}


def scalar_seed_controls(base, cap, expected=None):
    rows, count, stable_total, selected_words, matches = [], 0, 0, 0, []
    seen_by_width = {}
    for ancestor in range(base//2):
        word, stable, maximum, completed, residue = [1, ancestor], 0, 0, 0, ancestor
        for phase in range(1, cap+1):
            following = raw_image(word, base)
            if following[0] != 1:
                break
            word = following
            completed += 1
            count += 1
            residue = (4*residue+2) % (base-1)
            assert sum(word[1:]) % (base-1) == residue
            q = 2*sum(4**j for j in range(phase))
            recovered = ((residue-q)*pow(pow(4, phase, base-1), -1, base-1)) % (base-1)
            assert recovered == ancestor
            same_width = seen_by_width.setdefault(len(word), {})
            assert residue not in same_width
            same_width[residue] = ancestor
            if residue == q % (base-1):
                assert ancestor == 0
                selected_words += 1
            else:
                assert ancestor != 0
            if phase >= 2:
                value = sum(digit*base**i for i, digit in enumerate(word[1:]))
                assert value % (base+1) == (0 if len(word[1:]) % 2 else 2)
            compressed = word[1:]
            if len(compressed) < 3 or (compressed[0], compressed[-1]) != (base-4, 1):
                continue
            stable += 1
            radial = [compressed[i]+compressed[-1-i] for i in range((len(compressed)+1)//2)]
            decisive = next((i for i in range(1, len(radial)) if radial[i] != base-1), None)
            if decisive is not None:
                maximum = max(maximum, decisive)
                if decisive >= 3:
                    matches.append((ancestor, phase, decisive))
        stable_total += stable
        rows.append({"seed_digit": ancestor, "continuing_maps": completed,
                     "stable_states": stable, "maximum_stable_decision_depth": maximum})
    if expected is not None:
        assert rows == expected["rows"]
        assert count == expected["continuing_maps_examined"]
        assert stable_total == expected["stable_states_examined"]
        assert matches == expected["matches"] == []
        assert expected["seed_digits"] == base//2 and expected["per_seed_map_cap"] == cap
    return {"base": base, "ancestor_digits": base//2, "per_ancestor_map_cap": cap,
            "continuing_integer_maps_checked": count, "stable_states_checked": stable_total,
            "zero_ancestor_words_selected": selected_words,
            "distinct_residues_per_width_verified": True}


def main():
    path = ROOT/"results/raw_plateau_history.json"
    report = json.loads(path.read_text())
    assert report["status"] == "exact_seed_selector_P12_witness_and_positive_drive_frontier_certified"
    for source, digest in report["source_and_artifact_sha256"].items():
        assert sha256((ROOT/source).read_bytes()).hexdigest() == digest
    assert report["base1634_021_maps_beyond_saved_prefix"] == 0
    assert report["base1634_existing_021_map_cap"] == 8190
    frontier = audit_frontier(report["frontier"])
    witness = validate_witness(report["P12_witness"])
    assert (witness["base"], witness["raw_predecessor_depth"], witness["output_width"],
            witness["first_decisive_inner_depth"], witness["drive"]) == (1634, 12, 20, 3, 1)
    seed_controls = [scalar_seed_controls(base, 16) for base in (4, 6, 14)]
    seed_controls.append(scalar_seed_controls(1634, 32, report["two_digit_seed_control"]))
    old = json.loads((ROOT/"results/raw_plateau_completion.json").read_text())
    for row, item in zip(report["residue_comparisons"], [*old["witnesses"], report["P12_witness"]]):
        word, base = item["chain_least_first"][-1], item["base"]
        expected = 2*sum(4**j for j in range(len(word)-2)) % (base-1)
        assert row["actual_residue_mod_1633"] == sum(word[1:]) % 1633
        assert row["required_021_residue_mod_1633"] == expected
        assert row["actual_residue_mod_1633"] != expected
        value = sum(d*base**i for i, d in enumerate(word[1:]))
        assert value % (base+1) == (0 if len(word[1:]) % 2 else 2)
    sources = ("results/raw_plateau_history.json", "scripts/validate_raw_plateau_history.py",
               "scripts/validate_raw_plateau_acceptance.py", "scripts/validate_raw_plateau_carry_depth.py",
               "scripts/validate_raw_plateau_completion.py", "docs/raw-plateau-history.md")
    result = {"status": "independent_seed_selector_P12_chain_and_drive_frontier_verified",
              "sources_and_proof_sha256": {source: sha256((ROOT/source).read_bytes()).hexdigest() for source in sources},
              "frontier": frontier, "P12_witness": witness, "seed_selector_scalar_controls": seed_controls,
              "solver_negative_results_used_as_theorems": False,
              "scope": "Exact finite carry-frontier reconstruction and positive-chain arithmetic. The all-width maximal-history seed selector is proved by the documented modular argument; finite controls do not prove depth two."}
    (ROOT/"results/raw_plateau_history_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "frontier": frontier,
                      "P12_raw_maps_verified": witness["raw_maps_verified"],
                      "seed_control_integer_maps": sum(row["continuing_integer_maps_checked"] for row in seed_controls)}))


if __name__ == "__main__":
    main()
