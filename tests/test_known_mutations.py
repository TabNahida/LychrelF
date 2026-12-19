"""Independent digit checks for the documented multibase predecessor families."""

import json
from pathlib import Path
import unittest

from lychrelf.core import is_palindrome, reverse_add
from lychrelf.proofs import certify_seed


class KnownMutationTests(unittest.TestCase):
    def test_boolean_predecessors_coalesce_in_two_steps_at_unsampled_lengths(self):
        prefix = "10*23AB83E3B983CF*EC556*4**1"
        core = "F*C*1*F*5*5*F*2*C*F"
        suffix = "11*4F655DD**B299B3D38BB320G"
        alphabet = "0123456789ABCDEFG"
        self.assertEqual((prefix + core + suffix).count("*"), 17)
        source = Path(__file__).resolve().parents[1] / "results/known_examples.json"
        example = next(e for e in json.loads(source.read_text())["known_examples"] if e["base"] == 17)
        phase = example["pattern"]["phases"][0]
        masks = [0, (1 << 17) - 1, sum(1 << i for i in range(0, 17, 2))]
        masks += [1 << i for i in range(17)]
        for m in (0, 3, 11):
            reference = tuple(d for d, n, g in zip(
                phase["digits_most_first"], phase["initial_lengths"], phase["growth_per_cycle"])
                for _ in range(n + m * g))[::-1]
            target = reverse_add(reverse_add(reference, 17).result, 17).result
            for mask in masks:
                raw = prefix + "0" * (4 + m) + core + "G" * (4 + m) + suffix
                index = 0
                word = []
                for digit in raw:
                    if digit == "*":
                        digit = "G" if mask & (1 << index) else "0"
                        index += 1
                    word.append(alphabet.index(digit))
                digits = tuple(word[::-1])
                self.assertEqual(len(digits), 82 + 2 * m)
                self.assertFalse(is_palindrome(digits))
                first = reverse_add(digits, 17).result
                self.assertFalse(is_palindrome(first))
                self.assertEqual(reverse_add(first, 17).result, target)

    def test_shortened_seeds_recertify_from_the_original_number(self):
        root = Path(__file__).resolve().parents[1] / "results"
        short_count = 0
        for base in (11, 17):
            data = json.loads((root / f"known_mutations_base{base}_boundaries.json").read_text())
            for row in data["rows"]:
                if row["status"] != "proved_by_symbolic_family":
                    continue
                certificate = certify_seed(row["seed_decimal"], base, row["proposal"])
                self.assertEqual(certificate["status"], "proved_by_symbolic_family")
                if base == 17 and row["category"] == "paired_outer_deletion":
                    short_count += 1
                    self.assertEqual(row["initial_digit_count"], 76)
                    self.assertEqual(certificate["entry_step"], 12)
        self.assertEqual(short_count, 2)


if __name__ == "__main__":
    unittest.main()
