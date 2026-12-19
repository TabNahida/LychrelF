"""Independent raw-column checks of the closed safe pulse transient."""
import unittest

from lychrelf.odd_pulse_logarithmic_transient import (
    frontier, memory, output_alphabet, reference, safe_last_phase, three_a_killer,
)
from scripts.validate_odd_single_critical_depth import integer_columns


def project(row):
    a, d, e, f, pending = row
    return a, d, e, pending+e-f


def fibers(base, states):
    return {(a, d, e, f, rho-e+f) for a, d, e, rho in states
            for f in (0, 1) if 0 <= rho-e+f < base}


def advance(base, raw, outputs):
    return {target for row in raw for output in outputs
            for _, target in integer_columns(base, row, output)}


class LogarithmicTransientTests(unittest.TestCase):
    def check_safe_prefix(self, half):
        base, last = 2*half+1, safe_last_phase(half)
        raw = fibers(base, frontier(half, 2))
        ref = (0, 1, 2*half-2)
        for phase in range(2, last+1):
            self.assertEqual(raw, fibers(base, frontier(half, phase)))
            self.assertEqual((ref[0], ref[1], ref[2]+ref[1]-ref[0]),
                             reference(half, phase))
            if phase == last:
                break
            c, d, pending = ref
            options = []
            ranges = {(0, 0): (0, half), (0, 1): (half, 2*half-2),
                      (1, 0): (2, half), (1, 1): (half, 2*half)}
            for D in (0, 1):
                following = base*(1+d)-2*pending-1+c-2*D
                low, high = ranges[d, D]
                if low <= following <= high:
                    options.append((d, D, following))
            self.assertEqual(len(options), 1)
            ref = options[0]
            r_next = ref[2]+ref[1]-ref[0]
            self.assertEqual(r_next % 2, 0)
            outputs = (r_next//2, r_next//2+half)
            self.assertEqual(outputs, output_alphabet(half, phase))
            raw = advance(base, raw, outputs)
        self.assertLessEqual(memory(last)+6, half)
        self.assertGreater(memory(last+1)+6, half)

    def test_complete_small_safe_prefixes(self):
        for half in range(27, 4000, 4):
            self.check_safe_prefix(half)

    def test_large_family_prefixes(self):
        for exponent in (1, 5, 9, 13, 25, 49, 101):
            self.check_safe_prefix((1781**exponent-9)//4)

    def test_fixed_window_witnesses(self):
        for phase in (3, 10, 100, 1000):
            exponent = 1
            while (1781**exponent-9)//4 < memory(phase)+6:
                exponent += 4
            half = (1781**exponent-9)//4
            self.assertTrue(frontier(half, phase))
            self.assertLess(phase, 102*1781**(exponent-1)-2)

    def test_endpoint_margin_counterexamples(self):
        for half, phase, endpoint in ((39, 5, 79), (83, 6, 0)):
            base = 2*half+1
            raw = fibers(base, frontier(half, 2))
            for step in range(2, phase):
                z = 3*2**(step-2)
                C = half+1-z if step % 2 else z-1
                raw = advance(base, raw, (C, C+half))
            self.assertIn(endpoint, {project(row)[3] for row in raw})
            with self.assertRaises(ValueError):
                frontier(half, phase)

    def test_invalid_inputs(self):
        for half in (True, 26, 28, -1):
            with self.assertRaises(ValueError):
                frontier(half, 2)
        for phase in (True, 1, 2.5):
            with self.assertRaises(ValueError):
                memory(phase)

    def check_killer(self, half, r, s):
        record = three_a_killer(half, r, s)
        self.assertTrue(record['applies'])
        base = 2*half+1
        # This is stronger than a root frontier: every first-carry pair and
        # both second carries are supplied at each of the two scalar values.
        raw = fibers(base, {(a, d, e, rho) for a in (0, 1)
                            for d in (0, 1) for e in (0, 1)
                            for rho in record['source_values']})
        for outputs in record['outputs']:
            raw = advance(base, raw, outputs)
        self.assertFalse(raw)

    def test_killer_interval(self):
        for half in (35, 63, 127, 255, 511, 1023):
            for s in range(-half//16, half//16+1):
                if s % 2 == 0 or abs(s)*16 > half:
                    continue
                for r in range((21*half+31)//32, 43*half//64+1):
                    self.check_killer(half, r, s)

    def test_killer_certified_examples(self):
        self.check_killer(443, 301, 15)
        self.check_killer(2455, 1653, -33)

    def test_killer_declines_outside_condition(self):
        self.assertFalse(three_a_killer(443, 100, 15)['applies'])
        self.assertFalse(three_a_killer(443, 301, 401)['applies'])
        with self.assertRaises(ValueError):
            three_a_killer(443, 301, 2)


if __name__ == '__main__':
    unittest.main()
