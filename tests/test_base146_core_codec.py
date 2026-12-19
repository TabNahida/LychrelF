"""Literal inverse, malformed-input, and auxiliary-state controls."""

from itertools import product
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from lychrelf.base146_core_codec import Base146CoreCodec
from validate_base146_core_codec import half_step, old_operations_plus_K


class Base146CoreCodecTests(unittest.TestCase):
    def setUp(self):
        self.codec = Base146CoreCodec()

    def test_all_short_codes_in_all_three_states(self):
        for size in range(6):
            for symbols in product("1LK", repeat=size):
                code = "".join(symbols)
                width = code.count("1")+13*code.count("L")+14*code.count("K")
                word = self.codec.encode(code)
                self.assertEqual(self.codec.decode(word), code)
                self.assertEqual(len(word), 5+width)
                for state, offset in (("E", 7), ("R", 6)):
                    aux = self.codec.encode_auxiliary(code, state)
                    self.assertEqual(self.codec.decode_auxiliary(aux, state), code)
                    self.assertEqual(len(aux), offset+width)

    def test_same_width_codes_have_different_literals(self):
        words = [self.codec.encode(code) for code in ("LK", "KL", "L1L")]
        self.assertEqual(set(map(len, words)), {32})
        self.assertEqual(len(set(words)), 3)

    def test_auxiliary_identity_step_retains_state_information(self):
        for code in ("", "K1LK", "LL1K1K"):
            word = self.codec.encode_auxiliary(code, "E")
            self.assertEqual(word, self.codec.encode_auxiliary("1"+code, "R"))
            self.assertEqual(self.codec.decode_auxiliary(word, "R"), "1"+code)

    def test_nonrecursive_deep_context_and_integer_phases(self):
        code = "K"*1100+"L1KLL"
        chain = self.codec.encode_chain(code)
        self.assertEqual(self.codec.decode(chain[0]), code)
        # Independent integer arithmetic is reserved for a shorter mixed code.
        chain = self.codec.encode_chain("1L1KKLL1K")
        for phase, word in enumerate(chain):
            target = chain[phase+1] if phase < 3 else (145,)+chain[0]+(0,)
            self.assertEqual(half_step(word, phase % 2 == 0), target)

    def test_bad_codes_digits_and_auxiliary_states(self):
        for code in (None, ["K"], "2", "L K", "k"):
            with self.assertRaises(ValueError):
                self.codec.encode(code)
        for word in ((), None, (True,), (-1,), (146,), (36, 10, 92, 9), (0, 36, 10, 92, 9, 37)):
            with self.assertRaises(ValueError):
                self.codec.decode(word)
        with self.assertRaises(ValueError):
            self.codec.encode_auxiliary("K", "T")

    def test_damaged_contexts_and_asymmetric_padding(self):
        for code in ("LK", "L1K", "1LKKL1K"):
            word = self.codec.encode(code)
            with self.assertRaises(ValueError):
                self.codec.decode((145,)+word)
            with self.assertRaises(ValueError):
                self.codec.decode(word+(0,))
        word = list(self.codec.encode("LK"))
        word[6] = 71
        with self.assertRaises(ValueError):
            self.codec.decode(word)

    def test_K_only_extension_misses_the_first_auxiliary_K(self):
        old = old_operations_plus_K(32)
        self.assertEqual(len(old[32]), 34)
        self.assertNotIn(self.codec.encode("LK"), old[32])
        self.assertIn(self.codec.encode("KL"), old[32])
        self.assertIn(self.codec.encode("L1L"), old[32])


if __name__ == "__main__":
    unittest.main()
