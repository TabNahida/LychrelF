"""Exact template equivalence, boundary rotation, and rejected evidence."""

from copy import deepcopy
import unittest

from lychrelf.cli import trajectory
from lychrelf.core import int_from_digits
from lychrelf.families import classify_scan, equivalence_witness
from lychrelf.patterns import find_affine_cycle
from lychrelf.proofs import certify_seed


def transformed(phases, rotation, shift):
    period = len(phases)
    result = []
    for j in range(period):
        wrap, i = divmod(j + rotation, period)
        phase = deepcopy(phases[i])
        phase["phase"] = j
        phase["initial_lengths"] = [
            u + (shift + wrap) * v
            for u, v in zip(phase["initial_lengths"], phase["growth_per_cycle"])
        ]
        result.append(phase)
    return result


def materialize(phase, parameter):
    return tuple(d for d, u, v in zip(
        phase["digits_most_first"], phase["initial_lengths"],
        phase["growth_per_cycle"]
    ) for _ in range(u + parameter * v))[::-1]


def entry_row(phases):
    seed = int_from_digits(materialize(phases[0], 0), 2)
    pattern = {"start_step": 0, "period": len(phases), "phases": phases}
    certificate = certify_seed(seed, 2, pattern)
    if certificate["status"] != "proved_by_symbolic_family":
        raise AssertionError(certificate)
    return {"seed_decimal": seed, "status": "proved_by_symbolic_family",
            "pattern": pattern, "certificate": certificate}


class FamilyClassificationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pattern22 = find_affine_cycle(trajectory(22, 2, 100))
        cls.phases = cls.pattern22["phases"]

    def test_rotation_includes_boundary_parameter_increment(self):
        rotated = transformed(self.phases, 3, 2)
        witness = equivalence_witness(2, self.phases, rotated)
        self.assertIsNotNone(witness)
        self.assertEqual(witness["rotation"], 3)
        self.assertEqual(witness["parameter_shift"], 2)
        self.assertEqual(witness["iteration_shift"], 11)
        self.assertEqual([entry["reference_parameter_offset"]
                          for entry in witness["phase_map"]], [2, 3, 3, 3])
        for m in (0, 1, 17):
            for entry in witness["phase_map"]:
                self.assertEqual(
                    materialize(rotated[entry["candidate_phase"]], m),
                    materialize(self.phases[entry["reference_phase"]],
                                m + entry["reference_parameter_offset"]),
                )

    def test_reverse_shift_restricts_the_valid_domain(self):
        shifted = transformed(self.phases, 0, 4)
        witness = equivalence_witness(2, shifted, self.phases)
        self.assertEqual(witness["rotation"], 0)
        self.assertEqual(witness["parameter_shift"], -4)
        self.assertEqual(witness["candidate_parameter_min"], 4)

    def test_classifier_groups_exact_shifts_and_rotations(self):
        rows = [entry_row(self.phases), entry_row(transformed(self.phases, 1, 2)),
                entry_row(transformed(self.phases, 0, 3))]
        scan = {"base": 2, "proved": rows}
        original = deepcopy(scan)
        report = classify_scan(scan)
        self.assertEqual(scan, original)
        self.assertEqual(report["classified_rows"], 3)
        self.assertEqual(report["group_count"], 1)
        self.assertEqual(report["groups"][0]["seed_count"], 3)
        self.assertEqual(report["rejected"], [])
        for member in report["groups"][0]["members"]:
            self.assertIsNotNone(member["witness_to_representative"])

    def test_22_and_77_remain_separate(self):
        pattern77 = find_affine_cycle(trajectory(77, 2, 100))
        self.assertIsNone(equivalence_witness(2, self.phases, pattern77["phases"]))
        rows = []
        for seed, pattern in ((22, self.pattern22), (77, pattern77)):
            rows.append({"seed_decimal": seed, "status": "proved_by_symbolic_family",
                         "pattern": pattern, "certificate": certify_seed(seed, 2, pattern)})
        result = classify_scan({"base": 2, "proved": rows})
        self.assertEqual(result["group_count"], 2)
        self.assertEqual(result["rejected"], [])

    def test_tampered_constants_and_saved_status_do_not_prove_equivalence(self):
        row = entry_row(self.phases)
        row["pattern"]["phases"] = deepcopy(row["pattern"]["phases"])
        row["pattern"]["phases"][0]["initial_lengths"][1] += 1
        self.assertIsNone(equivalence_witness(2, self.phases, row["pattern"]["phases"]))
        result = classify_scan({"base": 2, "proved": [row]})
        self.assertEqual(result["classified_rows"], 0)
        self.assertEqual(result["rejected"][0]["reason"], "recertification_failed")

    def test_wrong_seed_and_phase_count_are_rejected(self):
        bad_seed = entry_row(self.phases)
        bad_seed["seed_decimal"] = 3
        bad_period = entry_row(self.phases)
        bad_period["pattern"]["period"] = 5
        result = classify_scan({"base": 2, "proved": [bad_seed, bad_period]})
        self.assertEqual(result["classified_rows"], 0)
        self.assertEqual(len(result["rejected"]), 2)

    def test_unproved_rows_and_other_bases_are_not_combined(self):
        row = entry_row(self.phases)
        row["status"] = "unresolved_within_limit"
        study = {"bases": [{"base": 2, "proved": [row]},
                           {"base": 4, "proved": []}]}
        result = classify_scan(study)
        self.assertEqual(result["ignored_nonproved_rows"], 1)
        self.assertEqual(result["claimed_proved_rows"], 0)
        self.assertEqual(result["group_count"], 0)

    def test_different_period_parameter_resampling_remains_separate(self):
        # The doubled cycle describes the same integer orbit but has a
        # different parameter scale. This restricted classifier keeps it
        # separate even though a stronger equivalence could merge it.
        doubled = []
        for j in range(8):
            wrap, i = divmod(j, 4)
            phase = deepcopy(self.phases[i])
            phase["phase"] = j
            phase["initial_lengths"] = [u + wrap * v for u, v in zip(
                phase["initial_lengths"], phase["growth_per_cycle"])]
            phase["growth_per_cycle"] = [2 * v for v in phase["growth_per_cycle"]]
            doubled.append(phase)
        self.assertIsNone(equivalence_witness(2, self.phases, doubled))
        result = classify_scan({"base": 2,
                                "proved": [entry_row(self.phases), entry_row(doubled)]})
        self.assertEqual(result["classified_rows"], 2)
        self.assertEqual(result["group_count"], 2)


if __name__ == "__main__":
    unittest.main()
