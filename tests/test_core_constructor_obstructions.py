"""Reject malformed all-width certificates and audit the border obstruction."""

from copy import deepcopy
import gzip
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from certify_core_constructor_obstructions import family_word
from validate_core_constructor_obstructions import (
    chain,
    check_compression,
    check_polynomials,
    direct_return,
    image,
    integer,
    normalize146,
    wrap_core_chains,
)


class CoreConstructorObstructionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        certificate = json.loads(gzip.decompress(
            (ROOT / "results/core_constructor_obstructions.json.gz").read_bytes()))
        cls.row = next(row for row in certificate["rows"] if row["base"] == 146)

    def test_exact_graph_compression_and_polynomial_certificate(self):
        self.assertEqual(check_compression(self.row)["useful_edges_covered"], 58)
        self.assertEqual(check_polynomials(self.row)["exact_polynomial_identities_checked"], 48)

    def test_modified_literal_is_rejected_even_with_unchanged_topology(self):
        row = deepcopy(self.row)
        row["compressed_grammar"]["paths"][0]["left"][0] -= 1
        with self.assertRaises(AssertionError):
            check_compression(row)

    def test_duplicate_or_missing_paths_are_rejected(self):
        for duplicate in (False, True):
            row = deepcopy(self.row)
            paths = row["compressed_grammar"]["paths"]
            if duplicate:
                paths.append(deepcopy(paths[0]))
            else:
                paths.pop()
            with self.assertRaises(AssertionError):
                check_compression(row)

    def test_missing_center_acceptance_is_rejected(self):
        row = deepcopy(self.row)
        state = next(state for state in row["states"] if state["useful"] and state["odd"])
        state["odd"] = False
        with self.assertRaises(AssertionError):
            check_compression(row)

    def test_high_degree_polynomial_corruption_is_rejected(self):
        row = deepcopy(self.row)
        numerator = next(iter(row["polynomial_certificate"]["state_numerators"].values()))
        numerator["203"] = 1
        with self.assertRaises(AssertionError):
            check_polynomials(row)

    def test_unbordered_family_and_phase_normalization(self):
        for repetitions in (0, 1, 7, 31):
            word = family_word(repetitions)
            self.assertEqual(len(word), 19 + 2 * repetitions)
            self.assertTrue(all(word[:n] != word[-n:] for n in range(1, len(word))))
            self.assertTrue(direct_return(integer(word, 146), 146, len(word)))
            source = word
            for phase in range(6):
                self.assertEqual(normalize146(source), (word, phase))
                source = image(source, 146)

    def test_wrappers_keep_the_outer_primitive_as_a_border(self):
        primitive = (36, 10, 92, 9, 37)
        source = primitive
        inner = chain(family_word(0), 146)
        for phase in range(6):
            for kind in ("I", "II"):
                output = wrap_core_chains(chain(source, 146), inner, 146, kind, 2)
                root, removed = normalize146(output[0])
                self.assertEqual(removed, phase)
                self.assertEqual(root[:len(primitive)], primitive)
                self.assertEqual(root[-len(primitive):], primitive)
                self.assertGreater(len(root), 2 * len(primitive))
            source = image(source, 146)


if __name__ == "__main__":
    unittest.main()
