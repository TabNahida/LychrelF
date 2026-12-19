"""Domain, source-validation, composition, and corruption controls."""

from copy import deepcopy
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from lychrelf.core_contexts import BASE146_LEFT, BASE146_RIGHT, CoreContext, validate_core_chain
from certify_core_contexts import formal_checks, formal_wrapper_I_checks, wrapper_context
from validate_core_contexts import audit_chain, check_context


class CoreContextTests(unittest.TestCase):
    BINARY = [[0, 1], [0, 1, 0], [1, 0, 1], [1, 0, 0, 0]]
    CHAIN146 = [[36, 10, 92, 9, 37], [36, 45, 102, 102, 46, 36],
                [72, 92, 59, 58, 91, 73], [73, 18, 4, 119, 5, 18, 72]]

    def test_formal_identities(self):
        self.assertEqual(formal_checks()["unrestricted_polynomial_identities"], 2)
        self.assertEqual(formal_wrapper_I_checks()["coefficient_identities"], 8)

    def test_padding_retains_inner_zero_and_is_not_identity(self):
        padding = CoreContext(2, (), ())
        output = padding.apply(self.BINARY)
        self.assertEqual(output[0], (1, 0, 1, 0))
        audit_chain(list(map(list, output)), 2)

    def test_base146_composition_and_noncommutativity(self):
        context = CoreContext(146, BASE146_LEFT, BASE146_RIGHT)
        pad = CoreContext(146, (), ())
        other = wrapper_context(self.CHAIN146, 146, "I", 1)
        for a, b in ((context, pad), (pad, context), (context, other), (other, context)):
            combined = a.compose(b)
            output = combined.apply(self.CHAIN146)
            self.assertEqual(output, a.apply(b.apply(self.CHAIN146)))
            self.assertEqual(combined.half_width, a.half_width + b.half_width)
            audit_chain(list(map(list, output)), 146)
        self.assertNotEqual(context.compose(pad), pad.compose(context))
        self.assertEqual(context.compose(other).compose(pad), context.compose(other.compose(pad)))

    def test_source_equations_are_checked(self):
        bad = deepcopy(self.CHAIN146)
        bad[2][2] += 1
        with self.assertRaisesRegex(ValueError, "four core equations"):
            CoreContext(146, BASE146_LEFT, BASE146_RIGHT).apply(bad)
        with self.assertRaisesRegex(ValueError, "widths"):
            validate_core_chain([self.BINARY[0][1:]] + self.BINARY[1:], 2)

    def test_wrapper_II_fixed_boundary_can_fail(self):
        with self.assertRaisesRegex(ValueError, "not integral"):
            wrapper_context(self.BINARY, 2, "II", 0)

    def test_context_corruption_is_detected_independently(self):
        context = CoreContext(146, BASE146_LEFT, BASE146_RIGHT)
        pairs = [[list(A), list(B)] for A, B in context.phase_pairs]
        check_context(146, list(context.left), list(context.right), pairs)
        for phase, side in ((1, 0), (2, 1), (4, 0)):
            corrupted = deepcopy(pairs)
            corrupted[phase][side][0] = (corrupted[phase][side][0] + 1) % 146
            with self.assertRaises(AssertionError):
                check_context(146, list(context.left), list(context.right), corrupted)

    def test_invalid_base_digits_widths_and_cross_base(self):
        for args in ((True, (), ()), (1, (), ()), (2, (True,), (0,)),
                     (2, (2,), (0,)), (2, (0,), ())):
            with self.assertRaises(ValueError):
                CoreContext(*args)
        with self.assertRaises(ValueError):
            CoreContext(2, (), ()).compose(CoreContext(3, (), ()))


if __name__ == "__main__":
    unittest.main()
