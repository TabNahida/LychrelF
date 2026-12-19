"""Literal-language, numerical, and malformed-input controls for the codec."""

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from lychrelf.shared_core_codec import SharedCoreCodec
from validate_shared_core_grammar import compressed_language
from validate_shared_core_codec import check_chain
from audit_unary_core_closure import audit


class SharedCoreCodecTests(unittest.TestCase):
    def test_all_small_literal_grammar_words(self):
        codec = SharedCoreCodec(26)
        grammar = compressed_language(codec.W, codec.F, 26, 26)
        seen = set()
        for row in grammar["T"]:
            for word in row:
                code = codec.decode(word)
                self.assertNotIn(code, seen)
                seen.add(code)
                self.assertEqual(codec.encode(code), word)
                self.assertEqual(not code.startswith("1"), word in grammar["X"][len(word)])

    def test_nested_codes_have_exact_numerical_return(self):
        for base in (26, 1010, 1106):
            codec = SharedCoreCodec(base)
            for code in ("", "1" * 9, "L11L", "LL11", "1L11L1L1L11", "L" * 40):
                chain = codec.encode_chain(code)
                check_chain(chain, base)
                self.assertEqual(codec.decode(chain[0]), code)
                self.assertEqual(codec.encode("1" + code), chain[2])
                self.assertEqual(len(chain[0]), codec.ell + code.count("1") + codec.L * code.count("L"))

    def test_malformed_digits_and_compositions(self):
        codec = SharedCoreCodec(26)
        for word in ((), (True,), (26,), (-1,), (6, 14), (0,) + codec.W, (25,) + codec.W):
            with self.assertRaises(ValueError):
                codec.decode(word)
        for code in (None, ["1"], "0", "L2", " l"):
            with self.assertRaises(ValueError):
                codec.encode(code)
        for base in (2, 10, 26.0, True):
            with self.assertRaises(ValueError):
                SharedCoreCodec(base)

    def test_broken_inner_literal_and_asymmetric_padding(self):
        codec = SharedCoreCodec(26)
        word = list(codec.encode("LL"))
        word[len(codec.W) + 1 + len(codec.F) + 1] += 1
        with self.assertRaises(ValueError):
            codec.decode(word)
        for code in ("L1L", "1L11L1L1L11"):
            with self.assertRaises(ValueError):
                codec.decode((25,) + codec.encode(code) + (0, 0))

    def test_older_unary_closure_really_misses_two_width_23_words(self):
        row = audit(23)
        self.assertEqual(row["first_missing_width"], 23)
        self.assertEqual(row["at_first_missing_width"], {"all": 4, "generated": 2})
        self.assertEqual({r["composition_code"] for r in row["missing_words"]}, {"L11L", "LL11"})


if __name__ == "__main__":
    unittest.main()
