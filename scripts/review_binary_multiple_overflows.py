"""Independent full-space audit of the multiple-overflow proof checkpoint.

The additional oracle builds each whole even-low state space directly;
it never lifts or prunes from a preceding width. Positive A reachability
and cyclic vertices are obtained by integer-bitset transitive closure.
Author-owned certificate and validation files are read without rewriting.
"""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))


def reverse(value, width):
    result = 0
    for _ in range(width):
        result = 2*result+(value & 1)
        value >>= 1
    return result


def step(width, state, carry):
    modulus = 1 << width
    low, high = state
    total = high+reverse(low, width)+carry
    overflow = int(total >= modulus)
    return ((low+reverse(high, width)) % modulus, total >> overflow), overflow


def close(rows):
    """Strict positive transitive closure, with no reflexive seed edges."""
    rows = rows[:]
    for middle, following in enumerate(rows):
        mask = 1 << middle
        for source, reachable in enumerate(rows):
            if reachable & mask:
                rows[source] = reachable | following
    return rows


def full_space(width):
    modulus = 1 << width
    states = [(x, y) for x in range(0, modulus, 2) for y in range(modulus//2, modulus)]
    index = {s: i for i, s in enumerate(states)}
    pair = {0: [set() for _ in states], 1: [set() for _ in states]}
    for source, state in enumerate(states):
        for first_carry in (0, 1):
            middle, first = step(width, state, first_carry)
            for second_carry in (0, 1):
                target, second = step(width, middle, second_carry)
                assert second == 1 and target in index
                pair[first][source].add(index[target])
    positive_a = close([sum(1 << target for target in following) for following in pair[0]])
    records = {}
    for run in (0, 1, 2):
        macros = []
        for source in range(len(states)):
            after_d = {source}
            for _ in range(run):
                after_d = {t for s in after_d for t in pair[1][s]}
            targets = 0
            for target in after_d:
                targets |= positive_a[target]
            macros.append(targets)
        reach = close(macros) if run else positive_a
        retained = [states[i] for i, targets in enumerate(reach) if targets >> i & 1]
        records[run] = {"full_states": len(states), "full_macro_edges": sum(r.bit_count() for r in macros),
                        "cyclic_states": retained}
    return records


def projection_checks():
    checks = 0
    for width in range(3, 8):
        modulus = 1 << width
        for low in range(modulus):
            for high in range(modulus//2, modulus):
                for added_low in (0, 1):
                    for added_high in (0, 1):
                        for carry in (0, 1):
                            extended = low+added_low*modulus, 2*high+added_high
                            target, overflow = step(width+1, extended, carry)
                            projected = target[0] % modulus, target[1]//2
                            actual = step(width, (low, high), (added_low+added_high+carry)//2)
                            assert actual == (projected, overflow)
                            checks += 1
    return checks


def forced_segment_checks():
    checks = 0
    for gap in range(65):
        width = gap+12
        modulus = 1 << width
        state = (-6) % modulus, reverse((-3) % modulus, width)
        for position, expected_delta in enumerate((1, 1)+(0, 1)*gap):
            state, delta = step(width, state, 1)
            assert delta == expected_delta
        expected = (-3*(1 << (gap+3))) % modulus, reverse((-3) % modulus, width)
        assert state == expected and state[0] % 4 == 0
        checks += 1
    return checks


def main():
    from scripts.validate_binary_multi_extra_overflow import verify_payload
    from scripts.validate_binary_overflow_schedules import verify_record
    source_names = [
        "docs/binary-multiple-extra-overflows.md", "docs/binary-single-extra-overflow.md",
        "lychrelf/binary_pulse_language.py", "lychrelf/exterior_block_lift.py",
        "lychrelf/binary_overflow_schedule.py", "scripts/certify_binary_multi_extra_overflow.py",
        "scripts/validate_binary_multi_extra_overflow.py", "tests/test_binary_multi_extra_overflow.py",
        "results/binary_multi_extra_overflow.json.gz", "results/binary_multi_extra_overflow_summary.json",
        "results/binary_multi_extra_overflow_validation.json",
        "results/binary_overflow_schedules.json.gz", "scripts/validate_binary_overflow_schedules.py",
        "docs/binary-multiple-overflow-review.md", "scripts/review_binary_multiple_overflows.py"]
    hashes = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in source_names}
    payload = json.loads(gzip.decompress((ROOT/"results/binary_multi_extra_overflow.json.gz").read_bytes()))
    for name, digest in payload["source_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest
    validator = verify_payload(payload)
    full_checks = []
    names = {0: "alternating_positive_control", 1: "isolated_pulses", 2: "double_pulse_clusters"}
    for width in range(3, 8):
        full = full_space(width)
        for run, name in names.items():
            layer = payload[name]["layers"][width-3]
            saved = [tuple(layer["states"][i]) for i in layer["retained_indices"]]
            assert full[run]["cyclic_states"] == saved
            full_checks.append({"width": width, "D_run": run, **full[run]})
        print("full-space recurrence matches", width, flush=True)
    projection = projection_checks()
    segments = forced_segment_checks()
    schedules = json.loads(gzip.decompress((ROOT/"results/binary_overflow_schedules.json.gz").read_bytes()))
    mixed_word = (1, 1)*2+(0, 1)*4+(1, 1)+(0, 1)
    canonical = min(mixed_word[i:]+mixed_word[:i] for i in range(len(mixed_word)))
    fixed = next(r for r in schedules["schedules"] if tuple(r["overflow"]) == canonical)
    assert fixed["status"] == "empty_recurrent_core" and fixed["layers"][-1]["width"] == 27
    fixed["overflow"] = tuple(fixed["overflow"])
    for layer in fixed["layers"]:
        layer["states"] = [tuple(s) for s in layer["states"]]
        layer["edges"] = [tuple(e) for e in layer["edges"]]
    fixed_audit = verify_record(fixed, expected_empty=True)
    review = {"status": "passed_no_conceptual_defect_found", "source_sha256": hashes,
              "author_validator_rerun": validator, "full_space_recurrent_checks": full_checks,
              "projection_steps_checked": projection,
              "forced_finite_segment_checks": {"gaps": [0, 64], "checks": segments},
              "mixed_fixed_schedule_cross_check": {
                  "canonical_word": "".join(map(str, canonical)), "empty_at_width": 27,
                  "independent_schedule_audit": fixed_audit},
              "conceptual_findings": {
                  "all_positive_gaps": "Least positive reachability closure is exact and uncapped.",
                  "recurrent_endpoint_lifting": "Projection preserves every step and macro label; only endpoints are restricted.",
                  "diagonal_fixed_gap_argument": "Valid for each recurring fixed finite gap; it does not assume simultaneous finite prefixes.",
                  "two_pulse_corollary": "Both positive, exactly one zero, and both zero cases are exhaustive.",
                  "periodic_mixed_scope": "Mixed singleton/double runs are necessary for any remaining nonalternating periodic schedule, not sufficient for existence.",
                  "remaining_open_case": "The general mixed-run class remains unresolved; increasingly separated isolated-pulse trajectories are not proved to exist."},
              "all_width_dependencies": [
                  "Exact exterior projection identity and finite-graph recurrence theorem.",
                  "Single-extra Lemmas 1 and 2 applied to the last ordinary pair.",
                  "Finite-phase diagonal compactness and forced eventually-one carry evolution."],
              "review_script": "scripts/review_binary_multiple_overflows.py",
              "review_script_sha256": sha256(Path(__file__).read_bytes()).hexdigest()}
    output = ROOT/"results/binary_multiple_overflow_review.json"
    output.write_text(json.dumps(review, indent=2)+"\n", encoding="utf-8")
    print("projection checks", projection, "fixed segments", segments)


if __name__ == "__main__":
    main()
