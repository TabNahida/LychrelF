"""Check diagnostic provenance and prevent solver answers becoming proof claims."""
import ctypes.util
from hashlib import sha256
import json
from pathlib import Path
import unittest

from lychrelf.center_growth_constraints import problem, replay_model, reverse, solve

ROOT = Path(__file__).resolve().parents[1]


class GrowthConstraintTests(unittest.TestCase):
    def test_query_rejects_invalid_scope(self):
        for family, width, timeout in (
                ('decimal', 0, 100), ('nineteen', -1, 100),
                ('nineteen', True, 100), ('senary', 1.5, 100),
                ('senary', 0, 0), ('senary', 0, True)):
            with self.assertRaises(ValueError):
                problem(family, width, timeout)

    def test_retained_width_reversal(self):
        self.assertEqual(reverse(1, 4, 19), 19**3)
        self.assertEqual(reverse(0, 0, 19), 0)
        with self.assertRaises(AssertionError):
            reverse(19, 1, 19)

    def test_column_arithmetic_cannot_wrap(self):
        # Both sides of every encoded equality fit, even before imposing
        # equality. This guards against accepting an overflow modulo 2^bits.
        for base, bits in ((6, 4), (19, 6)):
            for a in range(base):
                for b in range(base):
                    for carry in (0, 1):
                        total = a+b+carry
                        digit, outward = total % base, total // base
                        self.assertLess(total, 2**bits)
                        self.assertEqual(total, digit+base*outward)
                        self.assertLess(a+base*carry, 2**bits)

    def test_small_literal_centers_do_not_give_eighteen_map_returns(self):
        # All literal inputs, not merely one chosen split of each radial word.
        for width in range(3):
            for value in range(19**width):
                digits = [(value//19**i) % 19 for i in range(width)]
                self.assertFalse(replay_model('nineteen', digits))

    def test_saved_diagnostics_bind_exact_queries_and_sources(self):
        data = json.loads((ROOT/'results/center_growth_constraints_diagnostics.json').read_text())
        self.assertFalse(data['solver_unsat_used_as_mathematical_proof'])
        self.assertFalse(data['unknown_used_as_exclusion'])
        for name, expected in data['source_hashes'].items():
            self.assertEqual(sha256((ROOT/name).read_bytes()).hexdigest(), expected)
        expected_widths = {
            'senary': [8, 12, 16, 20, 24, 32, 48, 64, 96],
            'nineteen': [0, 1, 2, 4, 6, 8, 10, 12, 16, 20, 24, 32],
        }
        for family, widths in expected_widths.items():
            self.assertEqual([row['center_width'] for row in data['queries']
                              if row['family'] == family], widths)
        for row in data['queries']:
            query = problem(row['family'], row['center_width'], row['timeout_ms'])
            for key, value in query.items():
                if key not in ('smt2', 'variables'):
                    self.assertEqual(row[key], value)
            self.assertFalse(row['unsat_independently_certified'])
            self.assertIn(row['status'], ('sat', 'unsat', 'unknown'))
            if row['status'] == 'sat':
                self.assertTrue(row['sat_model_replayed'])
                self.assertTrue(replay_model(row['family'], row['center_digits_least_first']))
            else:
                self.assertFalse(row['sat_model_replayed'])

    @unittest.skipUnless(ctypes.util.find_library('z3'), 'optional system libz3 unavailable')
    def test_solver_interface_and_literal_replay_guard(self):
        result = solve(problem('nineteen', 0, 2000))
        self.assertIn(result['status'], ('unsat', 'unknown'))
        self.assertFalse(result['unsat_independently_certified'])
        # An intentionally underconstrained query reports SAT, but the empty
        # center fails the claimed return. The independent replay must reject it.
        forged = problem('nineteen', 0, 2000)
        forged['smt2'] = '(set-logic QF_BV)\n(check-sat)\n'
        with self.assertRaisesRegex(AssertionError, 'literal replay'):
            solve(forged)


if __name__ == '__main__':
    unittest.main()
