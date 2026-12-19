"""Proof and mutation controls for the two universal insertions."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
from certify_universal_core_insertions import audit_chain, formal_words, insertion_words
from validate_universal_core_insertions import core_column_operation, formal_audit
from certify_universal_core_lifts import Polynomial as EarlierPolynomial


class UniversalCoreInsertionTests(unittest.TestCase):
    CHAIN = [(6, 14, 7), (6, 20, 21, 6), (13, 16, 15, 13), (13, 3, 7, 3, 12)]

    def test_both_unrestricted_residual_audits(self):
        self.assertEqual(len(formal_words()["word_residual_identities"]), 8)
        self.assertEqual(formal_audit()["identities_checked"], 8)

    def test_existing_polynomial_ring_remains_six_variable(self):
        self.assertEqual(EarlierPolynomial.VARIABLES, ("b", "B", "w", "rw", "rz", "rf"))
        self.assertEqual(EarlierPolynomial.ZERO, (0,)*6)
        variable = EarlierPolynomial.variable(5)
        self.assertEqual(len(next(iter(variable*variable))), 6)

    def test_literal_base26_outputs_and_all_phases(self):
        alphabet = "0123456789ABCDEFGHIJKLMNOP"
        expected = {"I": "6E70C9ACPDGFD0C9ACP6E7", "II": "6E700JBIPDGFD0JBIPP6E7"}
        for kind in ("I", "II"):
            words = insertion_words(self.CHAIN, 26, kind)
            self.assertEqual("".join(alphabet[d] for d in words[0]), expected[kind])
            audit_chain(words, 26)
            for phase, word in enumerate(words):
                target = words[phase+1] if phase < 3 else (25,)+words[0]+(0,)
                self.assertEqual(core_column_operation(list(word), 26, phase % 2 == 0), list(target))

    def test_wrong_intermediate_is_rejected(self):
        words = insertion_words(self.CHAIN, 26, "I")
        changed = list(words[1])
        changed[len(changed)//2] = (changed[len(changed)//2]+1) % 26
        words[1] = tuple(changed)
        with self.assertRaises(AssertionError):
            audit_chain(words, 26)

    def test_mixed_iteration_preserves_domains_and_width_law(self):
        for kinds in (("I", "II"), ("II", "I")):
            chain = self.CHAIN
            for step, kind in enumerate(kinds, start=1):
                chain = insertion_words(chain, 26, kind)
                audit_chain(chain, 26)
                self.assertEqual(4*len(chain[0])+7, 5**step*(4*3+7))


if __name__ == "__main__":
    unittest.main()
