#!/usr/bin/env python3
"""Independent finite-language equivalence and full-exterior graph audit."""
from collections import deque
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_output_language import (
    UNIVERSAL, add_columns, check_dfa_structure, digest, image_nfa, integer,
    nfa_step, preserve, unpack,
)
from scripts.validate_binary_flexible_returns import (
    check_components, check_small_initial_controls, full_block_successors,
    independent_targets, reference_walk, reversal,
)
from scripts.validate_binary_guarded_returns import verify_bounds

CHECKPOINT = "results/padding_checkpoint_verification.json"
CHECKPOINT_SHA = "17d01c35435141e04466e49ebf005b7ece1fbf76a2250e5f73ca05479b352091"
RECOVERY = (("L", 0), ("R", 1), ("Z", 0), ("F", 0))


def verify_stage(previous, stage):
    """Compare every finite word with a separately derived column NFA."""
    saved = stage["automaton"]
    check_dfa_structure(saved)
    rows, accepting, initial = image_nfa(previous, stage["operation"], stage["alpha"])
    start = initial, saved["start"]
    seen, queue, subsets = {start}, deque([start]), set()
    while queue:
        source, claimed = queue.popleft()
        if source:
            subsets.add(source)
        assert bool(source & accepting) == (claimed in saved["accepting"]), "Recovery image mismatch"
        for symbol in range(7):
            following = nfa_step(rows, source, symbol)
            target = saved["rows"][claimed][symbol] if claimed >= 0 else -1
            pair = following, target
            if pair not in seen:
                seen.add(pair)
                queue.append(pair)
    assert stage["counts"] == {"nfa": len(rows), "subset": len(subsets), "minimal": len(saved["rows"])}
    return {"operation": stage["operation"], "alpha": stage["alpha"],
            "nfa_states": len(rows), "nonempty_subsets": len(subsets),
            "minimal_dfa_states": len(saved["rows"]), "equivalence_product_states": len(seen),
            "finite_center_symbols_checked": [4, 5, 6]}


def read_pairs(dfa, low, high, width):
    state = dfa["start"]
    digits_low, digits_high = unpack(low, width), list(reversed(unpack(high, width)))
    for bottom, top in zip(digits_low, digits_high):
        state = dfa["rows"][state][bottom + 2*top]
        if state < 0:
            return -1
    return state


def membership(dfa, value, width):
    pairs = width // 2
    low = value % (1 << pairs)
    high = value >> (width - pairs)
    state = read_pairs(dfa, low, high, pairs)
    if state < 0:
        return False
    terminal = 4 if width % 2 == 0 else 5 + ((value >> pairs) & 1)
    return dfa["rows"][state][terminal] in dfa["accepting"]


def verify_modulus_three(dfa):
    """Exhaust pair-prefix products, testing both possible finite parities."""
    # e and o are residues for an even and an odd final width respectively.
    start = dfa["start"], 0, 0, 1
    seen, queue, centers = {start}, deque([start]), 0
    while queue:
        state, even, odd, sign = queue.popleft()
        for symbol, residue in ((4, even), (5, odd), (6, (odd + sign) % 3)):
            if dfa["rows"][state][symbol] in dfa["accepting"]:
                assert residue == 0, "Recovery output is not divisible by three"
                centers += 1
        for symbol, target in enumerate(dfa["rows"][state][:4]):
            if target < 0:
                continue
            low, high = symbol % 2, symbol // 2
            following = target, (even + sign*(low-high)) % 3, (odd + sign*(low+high)) % 3, -sign
            if following not in seen:
                seen.add(following)
                queue.append(following)
    return {"complete": True, "reachable_pair_product_states": len(seen),
            "accepted_finite_centers_checked": centers, "all_outputs_divisible_by_three": True}


def small_image_controls(dfa):
    summaries = []
    for width in range(11):
        outputs = set()
        for value in range(1 << width):
            digits = unpack(value, width)
            for operation, alpha in RECOVERY:
                following, carry = add_columns(digits, alpha)
                if (operation in ("L", "R") and carry != 1) or (operation == "Z" and carry != 0):
                    break
                if operation == "R":
                    following.append(0)
                elif operation == "F":
                    following.append(carry)
                digits = following
            else:
                assert len(digits) == width + 2
                outputs.add(integer(digits))
        accepted = {value for value in range(1 << (width + 2)) if membership(dfa, value, width + 2)}
        assert accepted == outputs
        summaries.append({"source_width": width, "source_values_checked": 1 << width,
                          "output_width": width + 2, "distinct_outputs": len(outputs),
                          "output_values_sha256": hashlib.sha256(json.dumps(sorted(outputs)).encode()).hexdigest()})
    assert 72 % 24 == 0 and 72 % 8 == 0 and 72 < 1 << (10-3)
    assert not membership(dfa, 72, 10)
    assert read_pairs(dfa, 8, 2, 5) == -1
    assert not membership(dfa, 0, 0) and not membership(dfa, 0, 1) and not membership(dfa, 1, 1)
    return summaries


def exterior_walk(gap):
    zero, one = reference_walk(0), reference_walk(1)
    assert zero[:20] == one[:20] and zero[20:] == one[22:]
    return zero[:20] + one[20:22]*gap + zero[20:]


def candidate_rows(previous, width, dfa):
    modulus = 1 << (width - 1)
    choices = [(0, 0)] if width <= 3 else [(0, 0), (0, 1), (1, 0), (1, 1)]
    raw = sorted((u + a*modulus, 2*v + z) for u, v in previous for a, z in choices)
    admitted = []
    for low, high in raw:
        state = read_pairs(dfa, low, high, width)
        if state >= 0:
            admitted.append(((low, high), state))
    return raw, admitted


def verify_batch(batch, dfa, check_arithmetic=True):
    gaps = batch["gaps"]
    assert gaps in ([0], [0, 1], [0, 1, 2], [0, 1, 2, 3])
    assert batch["maximum_width"] == (10 if gaps == [0] else 21)
    assert batch["candidate_cap"] == 1000
    prior_states, prior_edges = [(0, 0)], {((0, 0), (0, 0))}
    summaries, walks = [], [exterior_walk(gap) for gap in gaps]
    for width, layer in enumerate(batch["layers"], 1):
        assert prior_states and layer["width"] == width <= batch["maximum_width"]
        raw, admitted = candidate_rows(prior_states, width, dfa)
        states = [state for state, _ in admitted]
        assert layer["states"] == [list(state) for state in states]
        assert layer["raw_lift_count"] == len(raw)
        assert layer["image_dfa_states"] == [q for _, q in admitted]
        assert len(states) <= batch["candidate_cap"]
        modulus = 1 << (width - 1)
        index = {state: i for i, state in enumerate(states)}
        edges = [tuple(edge) for edge in layer["edges"]]
        assert edges == sorted(set(edges))
        if check_arithmetic:
            expected = set()
            for i, source in enumerate(states):
                for walk in walks:
                    targets, _ = independent_targets(width, source, walk)
                    expected.update((i, index[target]) for target in targets if target in index
                        and ((source[0] % modulus, source[1] // 2),
                             (target[0] % modulus, target[1] // 2)) in prior_edges)
            assert set(edges) == expected, "Missing or unsupported return edge"
        _, internal, _ = check_components(states, edges, layer)
        prior_states = [states[i] for i in layer["retained_indices"]]
        prior_edges = {(states[a], states[b]) for a, b in internal}
        summaries.append([width, len(raw), len(states), len(edges), len(prior_states)])
        full_block_successors.cache_clear()
        reversal.cache_clear()
    if gaps in ([0], [0, 1]):
        expected_width, expected_bound, initial = (9, 6, 1) if gaps == [0] else (21, 49, 2)
        assert batch["status"] == "empty_recurrent_core" and batch["frontier"] is None
        assert not prior_states and len(batch["layers"]) == expected_width
        bound, widths = verify_bounds(batch["layers"])
        assert bound == batch["image_guarded_return_bound"] == expected_bound
        assert batch["required_middle_width"] == 2*expected_width
        assert batch["initial_unrestricted_returns"] == initial
        assert batch["all_middle_return_bound"] == initial + bound
        conclusion = {"component_bounds_by_width": widths, "all_middle_return_bound": initial + bound}
    else:
        assert prior_states and batch["status"] == "candidate_cap_incomplete"
        width = len(batch["layers"]) + 1
        raw, admitted = candidate_rows(prior_states, width, dfa)
        assert len(admitted) > 1000
        assert batch["frontier"] == {"width": width, "raw_lifts": len(raw), "candidate_states": len(admitted)}
        assert not {"all_middle_return_bound", "image_guarded_return_bound", "required_middle_width"} & set(batch)
        assert all("supported_path_bound" not in layer for layer in batch["layers"])
        conclusion = {"frontier": batch["frontier"], "return_bound_asserted": False}
    return {"gaps": gaps, "status": batch["status"], "graph_counts": summaries,
            "full_exterior_arithmetic_recomputed": check_arithmetic, **conclusion}


def validate(certificate, check_hashes=True, check_arithmetic=True):
    assert certificate["schema"] == "binary-recovery-image-v1"
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT / CHECKPOINT).read_text()))
    assert preserved == 934
    if check_hashes:
        for path, expected in certificate["source_hashes"].items():
            assert digest(path) == expected, path
    assert certificate["guards_at_each_return_boundary"] == 3 and certificate["image_state_cap"] == 100000
    for key in ("candidate_cap_applied_after_language_filter", "all_compatible_carries_retained", "finite_centers_in_image_language"):
        assert certificate[key] is True
    for key in ("graph_edges_asserted_realizable", "palindrome_avoidance_assumed",
                "gap_two_or_larger_obstruction_asserted", "arbitrary_gap_infinite_return_exclusion_asserted"):
        assert certificate[key] is False
    assert certificate["control_rejected_guarded_multiple_of_24"] == [72, 10]
    previous, stages = UNIVERSAL, []
    assert [(stage["operation"], stage["alpha"]) for stage in certificate["stages"]] == list(RECOVERY)
    for stage in certificate["stages"]:
        stages.append(verify_stage(previous, stage))
        previous = stage["automaton"]
    assert [stage["minimal_dfa_states"] for stage in stages] == [5, 47, 108, 448]
    modular = verify_modulus_three(previous)
    controls = small_image_controls(previous)
    assert [batch["gaps"] for batch in certificate["batches"]] == [[0], [0, 1], [0, 1, 2], [0, 1, 2, 3]]
    batches = [verify_batch(batch, previous, check_arithmetic) for batch in certificate["batches"]]
    frozen = json.loads(gzip.decompress((ROOT / "results/binary_flexible_returns_certificate.json.gz").read_bytes()))
    small = check_small_initial_controls(frozen["small_initial_controls"])
    return {"status": "passed", "preserved_non_overview_bindings": preserved,
            "recovery_image_stages": stages, "modular_language_check": modular,
            "finite_image_controls": controls, "batches": batches, "initial_width_controls": small,
            "imports_new_producer_arithmetic": False}


def main():
    path = ROOT / "results/binary_recovery_image_certificate.json.gz"
    result = validate(json.loads(gzip.decompress(path.read_bytes())))
    result["certificate_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / "results/binary_recovery_image_validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "preserved_non_overview_bindings": 934,
                      "bounds": [row.get("all_middle_return_bound") for row in result["batches"]],
                      "modular_language_check": result["modular_language_check"]}))


if __name__ == "__main__":
    main()
