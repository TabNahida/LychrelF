"""Independently audit center inflation using the defining integer raw map."""

from hashlib import sha256
from itertools import product
from math import gcd
import gzip
import json
from pathlib import Path

from validate_raw_plateau_completion import raw_image, validate_witness, value_of

ROOT = Path(__file__).resolve().parents[1]
REPORT = "results/uniform_plateau_buffers.json"


def expected_seed_residue(width, modulus=1633):
    value = 0
    for _ in range(width - 2):
        value = (4 * value + 2) % modulus
    return value


def scalar_center_controls():
    maps, configurations, exits = 0, 0, 0
    for base in (4, 6, 10, 14):
        for flank in (0, 1):
            for digits in product(range(base), repeat=2 * flank):
                for center in range(base):
                    configurations += 1
                    first = int(2 * center >= base)
                    middle = 2 * center + first - base * first
                    second = int(2 * middle >= base)
                    next_center = 2 * middle + second - base * second
                    outcomes = []
                    for length in (4, 5, 6, 9):
                        word = [1] + list(digits[:flank]) + [center] * length + list(digits[flank:])
                        following = raw_image(word, base)
                        maps += 1
                        if following[0] != 1:
                            outcomes.append(None)
                            exits += 1
                            continue
                        compressed, size = following[1:], flank + 2
                        assert compressed[size:-size] == [next_center] * (length - 3)
                        outcomes.append((compressed[:size], compressed[-size:]))
                    assert all(outcome == outcomes[0] for outcome in outcomes)
    assert maps == 16232
    return {"bases": [4, 6, 10, 14], "flank_widths_exhausted": [0, 1],
            "center_lengths_checked": [4, 5, 6, 9], "configurations": configurations,
            "integer_raw_maps": maps, "exiting_maps": exits,
            "scope": "Complete stated finite controls; the all-width assertion follows from the documented carry proof."}


def audit_report(report):
    assert report["status"] == "infinite_P11_depth_three_family_matches_seed_reversal_residues"
    assert report["base1634_existing_021_map_cap"] == 8190 and report["base1634_021_maps_added"] == 0
    for relative, expected in report["source_and_artifact_sha256"].items():
        assert sha256((ROOT/relative).read_bytes()).hexdigest() == expected
    small = report["small_witness"]
    expanded = report["first_residue_matched_witness"]
    small_row, expanded_row = validate_witness(small), validate_witness(expanded)
    assert (small_row["output_width"], expanded_row["output_width"]) == (55, 1629)
    assert expanded_row["radial_sums"][:4] == [1631, 1633, 1633, 2146]
    center = 22
    for phase, (word, longer, record) in enumerate(zip(small["chain_least_first"], expanded["chain_least_first"], report["protected_center_records"])):
        flank, length = 3 + 2 * phase, 37 - 3 * phase
        value = word[1:]
        assert record == {"phase": phase, "flank_width": flank, "center_length": length,
                          "center_digit": center, "low_flank": value[:flank],
                          "high_flank": value[-flank:]}
        assert value[flank:-flank] == [center] * length
        assert longer == [1] + value[:flank] + [center] * (length + 1574) + value[-flank:]
        actual = sum(longer[1:]) % 1633
        assert actual == expected_seed_residue(len(longer))
        if phase >= 2:
            width = len(longer) - 1
            expected_parity = 0 if width % 2 else 2
            assert value_of(longer[1:], 1634) % 1635 == expected_parity
        # In the open digit interval this is the unique representative;
        # it is independent of the production bulk-digit routine.
        center = (4 * center) % 1633
        assert 0 < center < 1633
    assert pow(4, 385, 1633) == 1
    assert all(pow(4, 385 // prime, 1633) != 1 for prime in (5, 7, 11))
    assert gcd(385 * 390, 1633) == 1
    classes = report["residue_alignment"]["classes"]
    assert len(classes) == 385 and {row["remainder"] for row in classes} == set(range(385))
    assert classes == sorted(classes, key=lambda row: row["extra_digits"])
    for row in classes:
        remainder, quotient, extra = row["remainder"], row["quotient"], row["extra_digits"]
        assert 0 <= quotient < 1633 and extra == remainder + 385 * quotient
        target = expected_seed_residue(55 + remainder)
        assert (550 + 390 * extra) % 1633 == target == row["matched_residue"]
    assert classes[0] == {"remainder": 34, "quotient": 4, "extra_digits": 1574, "matched_residue": 402}
    # A separate direct finite scan checks minimum insertion without the
    # generator's congruence inversion or its per-class formula.
    target, minimum = expected_seed_residue(55), None
    for extra in range(1575):
        if (550 + 390 * extra) % 1633 == target:
            minimum = extra
            break
        target = (4 * target + 2) % 1633
    assert minimum == 1574
    assert 628705 == 385 * 1633
    assert 628705 % 385 == 0 and (628705 * 390) % 1633 == 0
    source = json.loads(gzip.decompress((ROOT/"results/reachable_plateau_carries.json.gz").read_bytes()))
    orbit = next(row for row in source["rows"] if row["summary"]["base"] == 1634)
    comparison = orbit["records"][1626]
    assert comparison == report["saved_seed_comparison"]
    assert comparison["width"] + 1 == len(expanded["chain_least_first"][-1])
    assert (comparison["a"], comparison["e"]) == (953, 0) != (1630, 1)
    return {"small_chain_raw_maps": 11, "expanded_chain_raw_maps": 11,
            "additional_output_maps": 2, "protected_phase_words_checked": 24,
            "residue_classes_checked": 385, "minimum_insertion": 1574,
            "first_matched_output_width": 1629, "first_decisive_inner_depth": 3,
            "drive": 1, "matched_mod_1633": 402, "family_width_increment": 628705,
            "saved_seed_step_compared": 1626,
            "scope": "Finite scalar certificate plus arithmetic premises of the documented all-width inflation proof; no seed trajectory extension."}


def main():
    report = json.loads((ROOT/REPORT).read_text())
    result = audit_report(report)
    result["small_scalar_controls"] = scalar_center_controls()
    result["status"] = "independent_uniform_buffer_chain_residue_family_verified"
    bound = [REPORT, "scripts/validate_uniform_plateau_buffers.py", "scripts/validate_raw_plateau_completion.py",
             "docs/uniform-plateau-buffers.md"]
    result["sources_and_artifacts_sha256"] = {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in bound}
    (ROOT/"results/uniform_plateau_buffers_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({key: result[key] for key in ("status", "first_matched_output_width", "family_width_increment", "small_scalar_controls")}))


if __name__ == "__main__":
    main()
