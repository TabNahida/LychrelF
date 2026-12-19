"""Check carry-layout obstructions with independently replayed linear proofs."""

from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import unittest

from lychrelf.carry_skeletons import analyze_carry_skeleton
from lychrelf.powers import power_of_two_phases


class CarrySkeletonTests(unittest.TestCase):
    def test_all_published_controls_force_their_base_with_exact_witnesses(self):
        path = Path(__file__).resolve().parents[1] / "results/known_examples.json"
        for example in json.loads(path.read_text())["known_examples"]:
            base = example["base"]
            report = analyze_carry_skeleton(base, example["pattern"]["phases"])
            with self.subTest(base=base):
                self.assertEqual(report["status"], "verified_fixed_carry_base_obstruction")
                self.assertEqual(report["required_base"], str(base))
                self.assertEqual(report["free_dimension"], 0)
                total = {}
                for term in report["equation_combination"]:
                    equation = report["equations"][term["index"]]
                    for coefficient in equation["terms"]:
                        index = coefficient["index"]
                        total[index] = total.get(index, Fraction(0)) + (
                            Fraction(term["coefficient"]) * Fraction(coefficient["coefficient"]))
                self.assertEqual({i: x for i, x in total.items() if x}, {
                    report["base_variable_index"]: Fraction(1),
                    report["constant_index"]: Fraction(-base)})
                self.assertEqual(json.loads(json.dumps(report)), report)

    def test_preserved_columns_match_reference_and_reject_another_base_independently(self):
        phases = power_of_two_phases(8)
        unchanged = deepcopy(phases)
        report = analyze_carry_skeleton(8, phases, parameters=(0, 1, 3))
        values = [variable["reference_digit"] for variable in report["variables"]] + [8, 1]
        for equation in report["equations"]:
            self.assertEqual(sum(Fraction(t["coefficient"]) * values[t["index"]]
                                 for t in equation["terms"]), 0)
        relation = report["base_relation"]
        for other in (2, 7, 9, 10, 26):
            values[-2] = other
            self.assertEqual(sum(Fraction(t["coefficient"]) * values[t["index"]]
                                 for t in relation), other - 8)
        self.assertEqual(phases, unchanged)

    def test_splitting_fixed_runs_weakens_equality_constraints_but_base_remains_forced(self):
        phases = power_of_two_phases(2)
        split = analyze_carry_skeleton(2, phases)
        joined = analyze_carry_skeleton(2, phases, split_fixed_runs=False)
        self.assertGreater(split["digit_unknown_count"], joined["digit_unknown_count"])
        self.assertEqual(split["required_base"], joined["required_base"])
        self.assertEqual(split["parameters_used"], [0])
        self.assertEqual(analyze_carry_skeleton(2, phases, (0, 0))["equation_count"],
                         split["equation_count"])

    def test_invalid_or_uncertified_inputs_cannot_create_obstructions(self):
        phases = power_of_two_phases(2)
        corrupted = deepcopy(phases)
        corrupted[0]["initial_lengths"][0] += 1
        with self.assertRaises(ValueError):
            analyze_carry_skeleton(2, corrupted)
        for parameters in ((), (-1,), (True,), (1.5,)):
            with self.assertRaises(ValueError):
                analyze_carry_skeleton(2, phases, parameters)
        with self.assertRaises(TypeError):
            analyze_carry_skeleton(2, phases, split_fixed_runs=1)


if __name__ == "__main__":
    unittest.main()
