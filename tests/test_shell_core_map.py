"""Cross-check the exact two-step core map and normalization against digits."""

import json
from pathlib import Path
import unittest

from lychrelf.core import int_from_digits, reverse_add
from scripts.search_shell_core_map import core_step, four_step_return, normalized_orbit


def fixed_word(value, base, width):
    digits = []
    for _ in range(width):
        value, digit = divmod(value, base)
        digits.append(digit)
    assert not value
    return digits[::-1]


def shell(outer, base, width, value, k):
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    word = [alphabet.index(d) for d in outer["U"]] + [base - 1] * k
    word += fixed_word(value, base, width) + [0] * k
    word += [alphabet.index(d) for d in outer["V"]]
    return tuple(word[::-1])


class ShellCoreMapTests(unittest.TestCase):
    def test_core_map_for_all_recorded_outer_bases_against_digit_engine(self):
        path = Path(__file__).resolve().parents[1] / "results/base26_core_outer_boundaries.json"
        chosen = {}
        for row in json.loads(path.read_text())["rows"]:
            if row["accepted"] and row["base"] not in chosen:
                chosen[row["base"]] = row["accepted"][0]
        self.assertEqual(set(chosen), {2, 14, 20, 24, 26})
        checked = 0
        for base, outer in chosen.items():
            for width in (0, 1, 2, 3):
                bound = base**width
                for value in sorted({0, bound - 1, bound // 2, bound // 3, min(2, bound - 1)}):
                    image, _, failure = core_step(value, base, width)
                    if failure:
                        continue
                    for k in (1, 2, 5):
                        state = shell(outer, base, width, value, k)
                        for _ in range(2):
                            state = reverse_add(state, base).result
                        self.assertEqual(state, shell(outer, base, width + 1, image, k))
                        checked += 1
        self.assertGreater(checked, 30)

    def test_known_short_entry_and_four_step_return(self):
        report = normalized_orbit(2, 26, 1, 4)
        self.assertEqual(report["status"], "verified_core_recurrence")
        self.assertEqual(report["start_core_step"], 2)
        self.assertEqual(report["period_reverse_add_steps"], 4)
        self.assertEqual(report["shell_gain"], 1)
        self.assertEqual([r["value"] for r in report["states"]], [2, 82, 4427, 239707])
        direct = four_step_return(4427, 26, 3)
        self.assertEqual(direct["status"], "verified_core_recurrence")
        self.assertEqual(direct["return_value"], 25 * 26**4 + 26 * 4427)
        self.assertEqual(normalized_orbit(2, 26, 1, 3)["status"], "core_step_limit_reached")

    def test_normalization_preserves_full_number_and_increases_shell_parameter(self):
        outer = {"U": "1N5ELA6C", "V": "D59ME5N"}
        report = normalized_orbit(2, 26, 1, 8)
        states = report["states"]
        for index, state in enumerate(states):
            raw = shell(outer, 26, state["raw_image_width"], state["raw_image"],
                        1 + state["shell_shift"])
            if index + 1 < len(states):
                next_state = states[index + 1]
                normalized = shell(outer, 26, next_state["width"], next_state["value"],
                                   1 + next_state["shell_shift"])
            else:
                normalized = shell(outer, 26, report["return_core_width"],
                                   report["return_core_value"],
                                   1 + state["shell_shift"] + state["absorbed_pairs"])
            self.assertEqual(int_from_digits(raw, 26), int_from_digits(normalized, 26))

    def test_invalid_map_domains_are_not_promoted_to_cycle_claims(self):
        self.assertEqual(core_step(0, 26, 1)[2], "central_outside_width")
        self.assertEqual(core_step(25, 26, 1)[2], "image_outside_width")
        for value in (0, 25):
            self.assertNotEqual(normalized_orbit(value, 26, 1, 32)["status"],
                                "verified_core_recurrence")


if __name__ == "__main__":
    unittest.main()
