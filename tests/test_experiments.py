"""Check known trajectories and falsification of proposed run patterns."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from lychrelf.cli import run_scan, trajectory
from lychrelf.core import digits_from_int, int_from_digits
from lychrelf.patterns import find_affine_cycle
from lychrelf.proofs import certify_seed


class ExperimentTests(unittest.TestCase):
    def test_delayed_palindrome_and_initial_palindrome(self):
        states = trajectory(89, 10, 100)
        self.assertEqual(len(states) - 1, 24)
        self.assertEqual(int_from_digits(states[-1], 10), 8813200023188)
        self.assertEqual(len(trajectory(121, 10, 100)), 1)
        self.assertEqual(len(trajectory(196, 10, 0)), 1)

    def test_binary_cycle_discovery_and_future_prediction(self):
        states = trajectory(22, 2, 200)
        proposal = find_affine_cycle(states[:101])
        self.assertIsNotNone(proposal)
        self.assertEqual(proposal["status"], "empirical_pattern")
        self.assertEqual(proposal["period"], 4)
        self.assertGreaterEqual(proposal["validation_cycles"], 3)
        # Check another 100 trajectory states that the fitter never saw.
        for index in range(101, len(states)):
            cycle, phase = divmod(index - proposal["start_step"], proposal["period"])
            shape = proposal["phases"][phase]
            most_first = tuple(d for d, count, delta in zip(
                shape["digits_most_first"], shape["initial_lengths"],
                shape["growth_per_cycle"])
                for _ in range(count + cycle * delta))
            self.assertEqual(states[index], most_first[::-1])

    def test_pattern_must_survive_all_holdout_states(self):
        states = trajectory(22, 2, 100)
        states[-1] = digits_from_int(22, 2)
        self.assertIsNone(find_affine_cycle(states))
        self.assertIsNone(find_affine_cycle(trajectory(89, 10, 100)))
        self.assertIsNone(find_affine_cycle(trajectory(22, 2, 5)))

    def test_small_scan_uses_finite_status_and_exact_bounds(self):
        result = run_scan(1, 197, 10, 100)
        self.assertEqual(result["counts"], {
            "palindrome_found": 195, "unresolved_within_limit": 1})
        self.assertEqual([row["seed_decimal"] for row in result["unresolved"]], [196])
        result = run_scan(22, 23, 2, 100, pattern_steps=100)
        self.assertEqual(result["proved"][0]["pattern"]["period"], 4)
        self.assertEqual(result["proved"][0]["certificate"]["status"],
                         "proved_by_symbolic_family")
        self.assertTrue(result["proved"][0]["certificate"]["seed_prefix_verified"])

    def test_symbolic_family_must_match_seed_prefix(self):
        proposal = find_affine_cycle(trajectory(22, 2, 100))
        certificate = certify_seed(22, 2, proposal)
        self.assertEqual(certificate["status"], "proved_by_symbolic_family")
        wrong = {**proposal, "start_step": 0}
        self.assertEqual(certify_seed(22, 2, wrong)["status"], "rejected_seed_prefix")
        self.assertEqual(certify_seed(3, 2, proposal)["status"], "rejected_seed_prefix")

    def test_cli_json_output_and_error(self):
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory) / "trace.json"
            subprocess.run([sys.executable, "-m", "lychrelf", "trace", "196",
                            "--steps", "2", "--output", str(target)], check=True)
            report = json.loads(target.read_text())
            self.assertEqual(report["states"][-1]["digits"], "1675")
            self.assertEqual(report["states"][1]["carries_low_to_high"], [0, 1, 1, 1])
        invalid = subprocess.run(
            [sys.executable, "-m", "lychrelf", "trace", "196", "--base", "1"],
            text=True, capture_output=True)
        self.assertEqual(invalid.returncode, 2)
        self.assertIn("base must be at least 2", invalid.stderr)

    def test_symbolic_orbit_cli_proves_a_whole_template(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "phase.json"
            source.write_text(json.dumps({
                "digits_most_first": [1, 0, 1, 0, 1, 0],
                "initial_lengths": [1, 1, 2, 1, 1, 3],
                "growth_per_cycle": [0, 0, 1, 0, 0, 1]}))
            output = subprocess.run([
                sys.executable, "-m", "lychrelf", "symbolic-orbit", str(source),
                "--base", "2", "--max-steps", "4"],
                check=True, text=True, capture_output=True)
            report = json.loads(output.stdout)
            self.assertEqual(report["status"], "verified_symbolic_orbit")
            self.assertEqual(report["proposal"]["period"], 4)
            self.assertTrue(report["starting_template_verified"])
            self.assertFalse(report["seed_prefix_verified"])
            source.write_text("{")
            invalid = subprocess.run([
                sys.executable, "-m", "lychrelf", "symbolic-orbit", str(source),
                "--base", "2"], text=True, capture_output=True)
            self.assertEqual(invalid.returncode, 2)
            self.assertNotIn("Traceback", invalid.stderr)


if __name__ == "__main__":
    unittest.main()
