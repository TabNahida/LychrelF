"""Bounded independent controls for the binary mixed-language proof review."""

from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def reverse(value, width):
    result = 0
    for _ in range(width):
        result = 2 * result + value % 2
        value //= 2
    assert value == 0
    return result


def step(width, state, carry):
    x, y = state
    modulus = 1 << width
    low = (x + reverse(y, width)) % modulus
    high_sum = y + reverse(x, width) + carry
    overflow = int(high_sum >= modulus)
    return (low, high_sum >> overflow), overflow


def pair(width, state, first):
    targets = set()
    for low_carry, high_carry in product((0, 1), repeat=2):
        middle, d0 = step(width, state, low_carry)
        following, d1 = step(width, middle, high_carry)
        if (d0, d1) == (first, 1):
            targets.add(following)
    return targets


def apply(width, sources, sequence):
    states = set(sources)
    for first in sequence:
        states = {target for state in states for target in pair(width, state, first)}
    return states


def projection_controls():
    checked = 0
    for width in (2, 3, 4, 5):
        modulus = 1 << width
        for x in range(modulus):
            for y in range(modulus // 2, modulus):
                for a, z, carry in product((0, 1), repeat=3):
                    high, overflow = step(width + 1, (x + a * modulus, 2 * y + z), carry)
                    low, projected_overflow = step(width, (x, y), (a + z + carry) // 2)
                    assert overflow == projected_overflow
                    assert (high[0] % modulus, high[1] // 2) == low
                    checked += 1
    assert checked == 5440
    return checked


def local_language_controls():
    states = {(x, y) for x in range(0, 8, 2) for y in range(4, 8)}
    for state in states:
        assert not apply(3, {state}, (1, 1, 1))
    assert (6, 98) in apply(7, {(2, 111)}, (1, 1, 0, 0, 0, 0))
    assert (2, 111) in apply(7, {(6, 98)}, (1, 0))
    targets = pair(7, (122, 95), 1)
    for gap in range(1, 5):
        targets = {target for state in targets for target in pair(7, state, 0)}
        assert ((122, 95) in targets) == (gap == 4)
    return {"width_three_D_cubed_sources": 16, "width_seven_mixed_cycle_edges": 2,
            "isolated_return_first_gap": 4}


def main():
    certificate = "results/binary_mixed_pulses.json.gz"
    payload = json.loads(gzip.decompress((ROOT/certificate).read_bytes()))
    for relative, expected in payload["source_sha256"].items():
        assert sha256((ROOT/relative).read_bytes()).hexdigest() == expected
    record = payload["alternating_clusters"]
    assert record["phase_runs"] == [[1], [2]]
    assert record["status"] == "empty_recurrent_core" and record["unexpanded_frontier"] is None
    previous, totals = None, {"candidate_states": 0, "macro_edges": 0, "pair_evaluations": 0}
    for width, layer in enumerate(record["layers"], 3):
        assert layer["width"] == width
        candidates = ([(p, x, y) for p in (0, 1) for x in range(0, 8, 2) for y in range(4, 8)]
                      if width == 3 else sorted((p, x + a * (1 << (width - 1)), 2 * y + z)
                                               for p, x, y in previous for a, z in product((0, 1), repeat=2)))
        assert [tuple(state) for state in layer["states"]] == candidates
        previous = [candidates[index] for index in layer["retained_indices"]]
        assert len(candidates) == layer["statistics"]["candidate_states"]
        assert len(layer["edges"]) == layer["statistics"]["macro_edges"]
        assert len(layer["pair_table"]) == layer["statistics"]["pair_evaluations"]
        for source, target, run in layer["edges"]:
            phase = candidates[source][0]
            assert candidates[target][0] == 1 - phase and run == phase + 1
        for key in totals:
            totals[key] += layer["statistics"][key]
    assert len(record["layers"]) == 25 and width == 27 and previous == []
    assert totals == {"candidate_states": 21564, "macro_edges": 194395, "pair_evaluations": 154713}
    sources = ["docs/binary-mixed-pulse-languages.md", "lychrelf/binary_mixed_pulses.py",
               "scripts/certify_binary_mixed_pulses.py", "scripts/validate_binary_mixed_pulses.py",
               "tests/test_binary_mixed_pulses.py", "docs/binary-multiple-extra-overflows.md",
               certificate, "results/binary_mixed_pulses_summary.json",
               "docs/binary-mixed-pulse-review.md", "scripts/review_binary_mixed_pulses.py"]
    result = {"status": "conceptual_mixed_pulse_review_and_bounded_controls_passed",
              "conceptual_defects_found": [], "owner_files_modified": False,
              "projection_columns_exhausted_at_widths_2_through_5": projection_controls(),
              "local_language_controls": local_language_controls(),
              "saved_layer_bookkeeping": {"layers": 25, "empty_width": 27, **totals},
              "producer_repeated": False, "full_macro_validator_repeated": False,
              "sources_and_artifacts_sha256": {relative: sha256((ROOT/relative).read_bytes()).hexdigest() for relative in sources},
              "scope": "Conceptual arbitrary-gap, phase-lift and three-pulse review; bounded controls and source binding supplement the separate full certificate audit."}
    (ROOT/"results/binary_mixed_pulse_review.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({key: result[key] for key in ("status", "projection_columns_exhausted_at_widths_2_through_5", "local_language_controls", "saved_layer_bookkeeping")}))


if __name__ == "__main__":
    main()
