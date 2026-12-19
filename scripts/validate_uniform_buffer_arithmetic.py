"""Independent scalar audit of insertion arithmetic and the bounded buffer chain."""

from hashlib import sha256
import gzip
import json
from math import gcd
from pathlib import Path

from validate_raw_plateau_completion import raw_image, value_of

ROOT = Path(__file__).resolve().parents[1]
REPORT = "results/uniform_buffer_arithmetic.json"


def residue_sequence(modulus, length):
    values, current = [], 0
    for _ in range(length):
        values.append(current)
        current = (4 * current + 2) % modulus
    return values, current


def audit_small_classes(rows):
    evaluations = 0
    for row in rows:
        base, width, center, residue = (row[key] for key in ("base", "width", "center", "residue"))
        modulus, period = base - 1, row["insertion_period"]
        values, _ = residue_sequence(modulus, width + period)
        actual = [extra for extra in range(period)
                  if (residue + center * extra) % modulus == values[width + extra - 2]]
        assert actual == row["extra_classes"]
        assert period == row["seed_period"] * modulus // gcd(row["seed_period"] * center, modulus)
        evaluations += period
    assert len(rows) == 1256
    return {"parameter_cases": len(rows), "complete_period_insertion_lengths_checked": evaluations}


def audit_classification(rows):
    seed, after = residue_sequence(1633, 385)
    assert after == 0
    for prime, order in ((23, 11), (71, 35)):
        assert all(prime % candidate for candidate in range(2, int(prime**0.5) + 1))
        powers, current = [], 1
        while current not in powers:
            powers.append(current)
            current = 4 * current % prime
        assert current == 1 and len(powers) == order
        squares = {value * value % prime for value in range(1, prime)}
        assert set(powers) == squares and 2 in squares
        residues = {value % prime for value in seed}
        assert residues == {r for r in range(prime) if (3 * r + 2) % prime in squares}
    expected = [(1, 1540, 1633, 385, 628705, 628705),
                (23, 70, 781, 35, 27335, 2485),
                (71, 22, 805, 11, 8855, 253),
                (1633, 2, 385, 1, 385, 1)]
    for row, (common, digits, eligible, classes, period, without) in zip(rows, expected):
        residues = {value % common for value in seed}
        assert sum(r % common in residues for r in range(1633)) == eligible
        assert sum(value % common == 0 for value in seed) == classes
        assert sum(gcd(x, 1633) == common for x in range(1634)) == digits
        assert row["center_gcd"] == common and row["number_of_center_digits"] == digits
        assert row["matchable_residue_count"] == eligible
        assert row["classes_per_matchable_residue"] == classes
        assert row["complete_insertion_period"] == period
        assert row["return_period_divisor_with_seed_matching"] == period
        assert row["return_period_divisor_without_seed_matching"] == without
    assert 5 not in {value * value % 23 for value in range(1, 23)}
    assert gcd(385, 1633) == 1
    return seed


def audit_forward(control, seed):
    assert control["map_cap"] == control["maps_completed"] == 128
    assert control["status"] == "continuing_at_cap"
    assert control["actual_seed_maps_added"] == 0 and control["existing_actual_seed_cap"] == 8190
    frozen = json.loads((ROOT/"results/uniform_plateau_buffers.json").read_text())
    word = frozen["first_residue_matched_witness"]["chain_least_first"][0]
    source = json.loads(gzip.decompress((ROOT/"results/reachable_plateau_carries.json.gz").read_bytes()))
    saved = next(row for row in source["rows"] if row["summary"]["base"] == 1634)["records"]
    initial_residue = value_of(word[1:], 1634) % 1633
    exact_insertions = [extra for extra in range(628705)
                        if (initial_residue + 22 * extra) % 1633 == seed[(len(word) + extra - 2) % 385]]
    assert exact_insertions == control["common_successful_extra_classes"] and len(exact_insertions) == 385
    stable = []
    for phase, row in enumerate(control["phases"]):
        assert row["phase"] == phase and row["raw_width"] == len(word)
        compressed = word[1:]
        assert word[0] == 1 and len(word) == 1618 + phase
        center, flank, length = 22 * pow(4, phase, 1633) % 1633, 3 + 2 * phase, 1611 - 3 * phase
        assert compressed[flank:-flank] == [center] * length
        assert row["center_digit"] == center and row["protected_center_length"] == length
        assert row["conservative_flank_width"] == flank
        residue = value_of(compressed, 1634) % 1633
        assert residue == row["compressed_residue"] == seed[(len(word)-2) % 385]
        assert all((residue + center * extra) % 1633 == seed[(len(word) + extra - 2) % 385]
                   for extra in exact_insertions)
        assert sha256(json.dumps(word, separators=(",", ":")).encode()).hexdigest() == row["word_sha256"]
        old = saved[len(word) - 3]
        assert row["saved_seed_step"] == old["step"]
        assert row["saved_seed_low_four"] == old["low"] and row["saved_seed_high_four"] == old["high"]
        assert row["low_four"] == compressed[:4] and row["high_four"] == compressed[-4:][::-1]
        assert (compressed[:4], compressed[-4:][::-1]) != (old["low"], old["high"])
        radial = [compressed[i] + compressed[-1-i] for i in range((len(compressed)+1)//2)]
        is_stable = (compressed[0], compressed[-1]) == (1630, 1)
        depth = next((i for i in range(1, len(radial)) if radial[i] != 1633), None) if is_stable else None
        assert row["stable_endpoints"] == is_stable and row["stable_decision_depth"] == depth
        assert row["radial_prefix"] == radial[:4]
        if is_stable:
            stable.append([phase, depth])
        reduced = flank
        while reduced and compressed[reduced-1] == center and compressed[-reduced] == center:
            reduced -= 1
        assert row["minimum_equal_flank_width_with_this_bulk_digit"] == reduced
        if str(phase) in control["checkpoints_least_first"]:
            assert word == control["checkpoints_least_first"][str(phase)]
        if phase < 128:
            word = raw_image(word, 1634)
    assert len(control["phases"]) == 129 and len(word) == 1746
    assert stable == [[7, 1], [8, 1], [9, 1], [10, 1], [11, 3], [12, 1]]
    return {"integer_raw_maps": 128, "nonseed_states_compared": 129,
            "complete_first_phase_insertion_period_checked": 628705,
            "common_successful_insertion_classes": 385, "stable_phases_and_depths": stable,
            "arbitrary_depth_conclusion": False}


def audit_restricted_predecessor():
    frozen = json.loads((ROOT/"results/uniform_plateau_buffers_discovery.json").read_text())
    target = frozen["chain_least_first"][0][1:]
    radial = [target[i] + target[-1-i] for i in range((len(target)+1)//2)]
    matches = 0
    for total in range(3267):
        low = min(total, 1633)
        word = [1, low] + [822] * 40 + [total - low]
        following = raw_image(word, 1634)
        if following[0] != 1:
            continue
        value = following[1:]
        matches += [value[i] + value[-1-i] for i in range((len(value)+1)//2)] == radial
    assert matches == 0
    return {"one_flank_candidates_checked": 3267, "matches": 0,
            "general_nonmembership_inferred": False}


def main():
    report = json.loads((ROOT/REPORT).read_text())
    for relative, expected in report["source_and_artifact_sha256"].items():
        assert sha256((ROOT/relative).read_bytes()).hexdigest() == expected
    seed = audit_classification(report["base1634_classification"])
    checks = {"small_arithmetic": audit_small_classes(report["small_base_insertion_controls"]),
              "finite_forward_control": audit_forward(report["forward_control"], seed),
              "restricted_predecessor": audit_restricted_predecessor()}
    sources = [REPORT, "scripts/validate_uniform_buffer_arithmetic.py",
               "scripts/validate_raw_plateau_completion.py", "docs/uniform-buffer-arithmetic.md"]
    result = {"status": "independent_buffer_arithmetic_and_finite_control_audit_passed", "checks": checks,
              "sources_and_artifacts_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
              "scope": "Exact finite arithmetic and scalar witnesses audit the documented algebraic theorems; no arbitrary-depth or infinite-orbit inference."}
    (ROOT/"results/uniform_buffer_arithmetic_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "checks": checks}))


if __name__ == "__main__":
    main()
