"""Separate finite block discovery from exact seed certification."""

import unittest

from lychrelf.block_patterns import expand_phase, find_block_cycle
from lychrelf.cli import trajectory
from lychrelf.patterns import find_affine_cycle
from lychrelf.proofs import certify_block_seed


class BlockPatternTests(unittest.TestCase):
    def test_nonconstant_repeated_word_is_detected(self):
        # This synthetic sequence is NOT asserted to be a reverse-add orbit.
        # Its growing 12-block changes the number of digit runs each cycle.
        states = [tuple(map(int, ('3' + '12' * (m + 2) + '0')[::-1])) for m in range(12)]
        self.assertIsNone(find_affine_cycle(states, max_period=1, max_start=0))
        proposal = find_block_cycle(states, max_period=1, max_start=0, max_block_width=2)
        self.assertIsNotNone(proposal)
        self.assertEqual(proposal["phases"][0]["chunk_width"], 2)
        for m, state in enumerate(states):
            self.assertEqual(expand_phase(proposal["phases"][0], m), state)
        self.assertEqual(certify_block_seed(312120, 4, proposal)["status"], "not_verified")

    def test_real_binary_and_quaternary_seed_certificates(self):
        for base, seed, period in ((2, 22, 4), (4, 318, 6)):
            states = trajectory(seed, base, 120)
            proposal = find_block_cycle(states)
            self.assertEqual(proposal["period"], period)
            self.assertEqual(certify_block_seed(seed, base, proposal)["status"],
                             "proved_by_symbolic_block_family")
            bad = {**proposal, "start_step": 0}
            self.assertEqual(certify_block_seed(seed, base, bad)["status"], "rejected_seed_prefix")

    def test_holdout_corruption_is_rejected(self):
        states = [tuple(map(int, ('3' + '12' * (m + 2) + '0')[::-1])) for m in range(12)]
        states[-1] = (0, 2, 3)
        self.assertIsNone(find_block_cycle(states, max_period=1, max_start=0,
                                          max_block_width=2))
        self.assertIsNone(find_block_cycle(trajectory(89, 10, 100)))

    def test_invalid_bounds(self):
        for kwargs in ({"max_block_width": 0}, {"max_period": 0},
                       {"max_start": -1}, {"min_cycles": 3}, {"max_period": True}):
            with self.assertRaises(ValueError):
                find_block_cycle([], **kwargs)


if __name__ == "__main__":
    unittest.main()
