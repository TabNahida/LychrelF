"""Focused raw-arithmetic and failure-detection controls for the range scout."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from scripts.validate_odd_pulse_tail_range_controls import replay

ROOT = Path(__file__).resolve().parents[1]


class PulseRangeControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory(prefix='pulse-range-tests-')
        cls.executable = str(Path(cls.temp.name)/'scout')
        subprocess.run(['g++', '-O3', '-std=c++17', str(ROOT/'scripts/scout_odd_pulse_tail_range.cpp'),
                        '-o', cls.executable], check=True)

    @classmethod
    def tearDownClass(cls):
        cls.temp.cleanup()

    def trace(self, base):
        return json.loads(subprocess.check_output([self.executable, '--trace', str(base)]))

    def test_qualifying_baseline_raw_replay(self):
        result = replay(self.trace(887))
        self.assertEqual(result['tail_record']['phase'], 29)
        self.assertEqual(result['root_classification']['critical_phases'], [12, 114])

    def test_exceptional_endpoint_is_retained(self):
        result = replay(self.trace(55))
        self.assertEqual(result['tail_record']['first_boundary_mask'], 8)
        self.assertEqual(result['tail_record']['first_outer_endpoint'], 6)
        self.assertEqual(result['root_classification']['critical_count'], 0)

    def test_ordinary_boundary_is_distinct(self):
        result = replay(self.trace(87))
        self.assertEqual(result['tail_record']['first_boundary_mask'], 4)
        self.assertEqual(result['tail_record']['first_outer_endpoint'], -1)

    def test_survival_to_reference_endpoint(self):
        result = replay(self.trace(223))
        self.assertEqual(result['tail_record']['status'], 'reference_endpoint')
        self.assertEqual(result['tail_record']['first_target_boundary'], 13)

    def test_reference_gap_stops_the_model(self):
        result = replay(self.trace(95))
        self.assertEqual(result['tail_record']['status'], 'reference_gap')
        self.assertFalse(result['root_classification']['stationary_positive'])

    def test_target_survivor_need_not_be_qualifying(self):
        result = replay(self.trace(167))
        self.assertEqual(result['tail_record']['first_target_boundary'], 8)
        self.assertEqual(result['root_classification']['critical_count'], 0)

    def test_wrong_projected_state_is_rejected(self):
        trace = deepcopy(self.trace(887))
        trace['layers'][4]['states'][0][3] += 1
        with self.assertRaises(AssertionError):
            replay(trace)

    def test_wrong_boundary_metadata_is_rejected(self):
        trace = deepcopy(self.trace(55))
        trace['record']['first_boundary_mask'] = 0
        with self.assertRaises(AssertionError):
            replay(trace)

    def test_out_of_documented_arithmetic_range_is_rejected(self):
        result = subprocess.run([self.executable, '100000001'], capture_output=True)
        self.assertEqual(result.returncode, 2)


if __name__ == '__main__':
    unittest.main()
