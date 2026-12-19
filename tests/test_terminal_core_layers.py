"""Check that immediate final-center tests preserve both width parities."""

from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"scripts"))
from search_parametric_core_layers import analyze as retained_search
from search_terminal_core_layers import analyze as streamed_search


class TerminalCoreLayerTests(unittest.TestCase):
    def test_even_and_odd_terminal_centers_match_retained_search(self):
        for width in (1, 2, 3, 4, 5, 6):
            with self.subTest(width=width), redirect_stdout(StringIO()):
                retained = retained_search(width)
                streamed = streamed_search(width)
                self.assertIsNone(streamed["cap"])
                self.assertTrue(streamed["minimum_widths_proved"])
                self.assertEqual(streamed["observed_bases_and_shortest_saved_widths"],
                                 retained["isolated_bases_and_minimum_widths"])
                identity = lambda row: (row["integer_witness"]["base"], row["width"],
                                        tuple(row["integer_witness"]["digits_most_first"]))
                self.assertEqual(sorted(map(identity, streamed["accepting_paths"])),
                                 sorted(map(identity, retained["accepting_paths"])))
                self.assertEqual(streamed["layers"][-1]["next_stored_states"], 0)

    def test_state_cap_never_claims_complete_minimum_widths(self):
        with redirect_stdout(StringIO()):
            report = streamed_search(9, state_threshold=1)
        self.assertEqual(report["cap"], "state_threshold")
        self.assertFalse(report["minimum_widths_proved"])
        self.assertFalse(report["layers"][-1]["complete"])
        self.assertEqual(report["status"], "terminal_stream_search_incomplete")

    def test_time_cap_never_claims_complete_minimum_widths(self):
        with redirect_stdout(StringIO()):
            report = streamed_search(9, seconds=1e-30)
        self.assertEqual(report["cap"], "seconds")
        self.assertFalse(report["minimum_widths_proved"])
        self.assertEqual(report["layers"][-1]["processed_sources"], 0)


if __name__ == "__main__":
    unittest.main()
