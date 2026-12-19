"""Arithmetic and specialization controls for two independent core sources."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
from lychrelf.core_wrappers import shift_core_chain, wrap_core_chains
from certify_core_wrappers import formal_checks
from certify_universal_core_insertions import insertion_words
from validate_core_wrappers import audit_columns, formal_audit


class CoreWrapperTests(unittest.TestCase):
    CHAIN = [[6, 14, 7], [6, 20, 21, 6], [13, 16, 15, 13], [13, 3, 7, 3, 12]]
    BINARY = [[0, 1], [0, 1, 0], [1, 0, 1], [1, 0, 0, 0]]

    def test_both_formal_proofs(self):
        self.assertEqual(len(formal_checks()["identities"]), 8)
        self.assertEqual(len(formal_audit()["identities"]), 8)

    def test_old_insertions_are_exact_specializations(self):
        for base, chain in ((26, self.CHAIN), (2, self.BINARY)):
            shifted = shift_core_chain(chain, base)
            audit_columns(shifted, base)
            for kind in ("I", "II"):
                inner = shifted if kind == "I" else chain
                output = wrap_core_chains(chain, inner, base, kind)
                self.assertEqual(list(map(tuple, output)), insertion_words(chain, base, kind))

    def test_independent_widths_and_nested_sources(self):
        inner = [list(w) for w in insertion_words(self.CHAIN, 26, "II")]
        for kind in ("I", "II"):
            for extension in (0, 2, 7):
                output = wrap_core_chains(self.CHAIN, inner, 26, kind, extension)
                audit_columns(output, 26)
                self.assertEqual(len(output[0]), 4*3+22+6+(kind == "II")+2*extension)

    def test_leading_zero_width_is_preserved(self):
        output = wrap_core_chains(self.BINARY, shift_core_chain(self.BINARY, 2), 2, "II", 3)
        self.assertEqual(output[0][0], 0)
        self.assertEqual(len(output[0]), 4*2+3+7+2*3)
        audit_columns(output, 2)

    def test_corrupted_intermediate_is_rejected(self):
        words = wrap_core_chains(self.CHAIN, shift_core_chain(self.CHAIN, 26), 26, "I", 1)
        words[1][len(words[1])//2] = (words[1][len(words[1])//2]+1) % 26
        with self.assertRaises(AssertionError):
            audit_columns(words, 26)


if __name__ == "__main__":
    unittest.main()
