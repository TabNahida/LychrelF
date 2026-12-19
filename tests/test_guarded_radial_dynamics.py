"""Check local certification against full digit words and actual interiors."""
from itertools import product
import unittest

from lychrelf.guarded_radial_dynamics import guarded_radial_iterate, guarded_radial_step


def literal_q(digits, base):
    carry, first = 0, []
    for a, b in zip(digits, reversed(digits)):
        carry, digit = divmod(a+b+carry, base)
        first.append(digit)
    if carry:
        return None, first
    carry, second = 1, []
    for a, b in zip(first, reversed(first)):
        carry, digit = divmod(a+b+carry, base)
        second.append(digit)
    return second+[carry], first


def radial(digits, count):
    return tuple(digits[j]+digits[-1-j] for j in range(count))


class GuardedRadialTests(unittest.TestCase):
    def test_every_small_full_word_and_leading_zero(self):
        statuses = set()
        for base in (2, 3, 4, 5):
            for width in (4, 5, 6):
                for digits in product(range(base), repeat=width):
                    count = width//2
                    result = guarded_radial_step(radial(digits, count), base)
                    statuses.add(result.status)
                    actual, first = literal_q(digits, base)
                    if result.status == 'first_sum_overflow':
                        self.assertIsNone(actual)
                    elif result.status == 'certified':
                        self.assertIsNotNone(actual)
                        self.assertEqual(result.first_addition_sums, radial(first, count-1))
                        self.assertEqual(result.output, radial(actual, count-1))
        self.assertEqual(statuses, {'certified', 'first_sum_overflow', 'needs_interior'})

    def test_arbitrary_interior_completions_and_splits(self):
        base = 7
        for pairs in ((0, 0, 0), (2, 8, 3), (1, 8, 2), (4, 8, 2)):
            result = guarded_radial_step(pairs, base)
            self.assertEqual(result.status, 'certified')
            splits = [tuple((low, a-low) for low in range(max(0, a-base+1), min(a, base-1)+1))
                      for a in pairs]
            for chosen in product(*splits):
                for center_width in range(3):
                    for center in product(range(base), repeat=center_width):
                        digits = [x[0] for x in chosen]+list(center)+[x[1] for x in reversed(chosen)]
                        actual, _ = literal_q(digits, base)
                        self.assertIsNotNone(actual)
                        self.assertEqual(radial(actual, 2), result.output)

    def test_neutral_unknown_is_not_undefined(self):
        for base in (3, 5, 19, 147):
            m = base//2
            for radius in range(2, 7):
                outputs = []
                for center in (0, m):
                    digits = [0]*radius+[center]+[m]*radius
                    result = guarded_radial_step(radial(digits, radius), base)
                    self.assertEqual(result.status, 'needs_interior')
                    actual, _ = literal_q(digits, base)
                    self.assertIsNotNone(actual)
                    outputs.append(actual[0]+actual[-1])
                self.assertEqual(outputs, [0, 1])
        # A neutral first pair can make Q defined or undefined.
        for digits, expected in (([0, 0, 0, 4], True), ([0, 4, 4, 4], False)):
            result = guarded_radial_step(radial(digits, 2), 5)
            self.assertEqual(result.status, 'needs_interior')
            self.assertEqual(literal_q(digits, 5)[0] is not None, expected)

    def test_one_lookahead_pair_is_necessary(self):
        for base in (3, 5, 19):
            for output_pairs in range(1, 6):
                same = [0]*output_pairs
                results = [guarded_radial_step(same+[last], base) for last in (0, base)]
                self.assertTrue(all(r.status == 'certified' for r in results))
                self.assertEqual(results[0].output[:-1], results[1].output[:-1])
                self.assertEqual(results[1].output[-1]-results[0].output[-1], 1)

    def test_multiple_steps_use_actual_temporal_cones(self):
        base, steps = 5, 2
        checked = 0
        for pairs in product(range(2*base-1), repeat=4):
            low = [min(a, base-1) for a in pairs]
            high = [a-d for a, d in zip(pairs, low)]
            digits = low+high[::-1]
            prefix, records = guarded_radial_iterate(radial(digits, 4), base, steps)
            actual = list(digits)
            for index, record in enumerate(records):
                actual, _ = literal_q(actual, base)
                if record.status == 'certified':
                    self.assertEqual(record.output, radial(actual, 3-index))
                elif record.status == 'first_sum_overflow':
                    self.assertIsNone(actual)
                else:
                    break
            if all(r.status == 'certified' for r in records):
                self.assertEqual(prefix, radial(actual, 2))
                checked += 1
        self.assertGreater(checked, 0)

    def test_invalid_inputs(self):
        for pairs, base in (([0], 3), ([0, True], 3), ([0, 5], 3), ([0, 0], True)):
            with self.assertRaises(ValueError):
                guarded_radial_step(pairs, base)
        with self.assertRaises(ValueError):
            guarded_radial_iterate([0, 0], 3, 2)


if __name__ == '__main__':
    unittest.main()
