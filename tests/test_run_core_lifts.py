"""Run-lift algebra, retained zero widths, and unequal-symbol mixtures."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from lychrelf.run_core_lifts import palindromic_run_lift, run_lift_blocks
from certify_run_core_lifts import formal_checks
from certify_universal_core_lifts import core_chain, lift_blocks
from validate_run_core_lifts import audit_chain, formal_audit


class RunCoreLiftTests(unittest.TestCase):
    def test_independent_formal_proofs(self):
        self.assertEqual(formal_checks()["coefficient_identities"], 24)
        audit = formal_audit()
        self.assertEqual(audit["table_identities_checked"], 8)
        self.assertEqual(audit["maximum_tracked_variable_degrees"], [6, 3, 1, 1, 1, 1, 2])

    def test_width_zero_runs_and_leading_zero_cores(self):
        for base, word in ((2, [0, 1]), (26, [13, 16, 15, 13])):
            chain = core_chain(word, base)
            for kind in ("A", "B"):
                self.assertEqual(run_lift_blocks(chain, base, kind), lift_blocks(chain, base, kind))
                for extension in (0, 1, 5):
                    blocks = run_lift_blocks(chain, base, kind, extension)
                    width = 2*len(word)+(3 if kind == "A" else 4)+2*extension
                    self.assertEqual([len(block) for block in blocks], [width]*4)
                    for n in (0, 1, 3):
                        audit_chain([block*n+tail for block, tail in zip(blocks, chain)], base)

    def test_mixtures_use_complete_symbols_and_preserve_source(self):
        chain = core_chain([0, 1], 2)
        original = [word[:] for word in chain]
        for symbols in ([], [("A", 7)], [("A", 1), ("B", 3), ("A", 1)],
                        [("B", 0), ("A", 4), ("A", 4), ("B", 0)]):
            lifted = palindromic_run_lift(chain, 2, symbols)
            audit_chain(lifted, 2)
        self.assertEqual(chain, original)
        with self.assertRaises(ValueError):
            palindromic_run_lift(chain, 2, [("A", 1), ("B", 0), ("A", 2)])

    def test_rejected_constructor_domains(self):
        chain = core_chain([0, 1], 2)
        for base in (True, 1, 2.0):
            with self.assertRaises(ValueError):
                run_lift_blocks(chain, base, "A")
        for extension in (-1, True, 0.5):
            with self.assertRaises(ValueError):
                run_lift_blocks(chain, 2, "A", extension)
        with self.assertRaises(ValueError):
            run_lift_blocks(chain, 2, "C")
        for broken in ([], [[], [], [], []], [[2, 1]]+chain[1:], chain[:-1]):
            with self.assertRaises(ValueError):
                palindromic_run_lift(broken, 2, [])


if __name__ == "__main__":
    unittest.main()
