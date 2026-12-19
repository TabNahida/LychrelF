"""Canonical composition codes for three certified complete core languages.

The symbols ``1`` and ``L`` have weights 1 and 2*len(W)+3. This codec is
complete only for bases 26, 1010, and 1106, whose entire carry graphs were
certified separately. See docs/shared-core-codec.md for the all-width proof.
Digits are most significant first; intermediate leading zeros are retained.
"""

from .core_wrappers import shift_core_chain, wrap_core_chains
from .run_core_lifts import palindromic_run_lift


MINIMAL_CORES = {
    26: (6, 14, 7),
    1010: (253, 62, 898, 384, 448, 851, 82, 771, 82, 850, 448, 384, 899, 62, 253),
    1106: (276, 70, 708, 73, 545, 907, 907, 545, 73, 707, 69, 277),
}


def _column_operation(word, base, shifted):
    """Evaluate one core half-step without converting words to integers."""
    low = word[::-1]
    result, carry = [], 0 if shifted else 1
    for i in range(len(word) + int(shifted)):
        if shifted:
            total = carry + (low[i] if i < len(word) else -1)
            total += word[i - 1] if i else base - 1
        else:
            total = carry + low[i] + word[i]
        carry, digit = divmod(total, base)
        result.append(digit)
    if carry != 0:
        raise ValueError("word is outside the raw core map's width domain")
    return tuple(result[::-1])


def _image(word, base):
    return _column_operation(_column_operation(word, base, True), base, False)


def _shift(chain, exponent, base):
    """Use Phi^2(C)=M C 0 to shift all four phases in linear output time."""
    if exponent % 2:
        chain = shift_core_chain(chain, base)
    count = exponent // 2
    zeros, maxima = (0,) * count, (base - 1,) * count
    return tuple((maxima + tuple(w) + zeros) if i % 2 == 0
                 else (zeros + tuple(w) + maxima)
                 for i, w in enumerate(chain))


class SharedCoreCodec:
    """Encode/decode all exact returning cores in one certified base."""

    def __init__(self, base):
        if isinstance(base, bool) or not isinstance(base, int) or base not in MINIMAL_CORES:
            raise ValueError("complete composition codecs exist here only for bases 26, 1010, and 1106")
        self.base = base
        self.W = MINIMAL_CORES[base]
        Z = _column_operation(self.W, base, True)
        self.F = _column_operation(Z, base, False)
        Y = _column_operation(self.F, base, True)
        self.chain = self.W, Z, self.F, Y
        if _column_operation(Y, base, False) != (base - 1,) + self.W + (0,):
            raise ValueError("the declared source core does not return")
        self.ell, self.L = len(self.W), 2 * len(self.W) + 3
        self.barW = tuple(base - 1 - d for d in self.W)
        self.barF = tuple(base - 1 - d for d in self.F)

    def encode_chain(self, code):
        """Return the four-phase chain encoded by a finite string over 1,L."""
        if not isinstance(code, str) or any(symbol not in "1L" for symbol in code):
            raise ValueError("a composition code must be a string over the symbols 1 and L")
        frames, cursor = [], 0
        while True:
            start = cursor
            while cursor < len(code) and code[cursor] == "1":
                cursor += 1
            phase = cursor - start
            if cursor == len(code):
                chain = _shift(self.chain, phase, self.base)
                break
            cursor += 1  # First L.
            start = cursor
            while cursor < len(code) and code[cursor] == "1":
                cursor += 1
            units = cursor - start
            if cursor == len(code):
                chain = palindromic_run_lift(
                    self.chain, self.base, [("B" if units % 2 else "A", units // 2)])
                chain = _shift(chain, phase, self.base)
                break
            frames.append((phase, units))
            cursor += 1  # Second L; the suffix is the inner core's code.
        for phase, units in reversed(frames):
            chain = wrap_core_chains(self.chain, chain, self.base,
                                     "II" if units % 2 else "I", units // 2)
            chain = _shift(chain, phase, self.base)
        return tuple(tuple(w) for w in chain)

    def encode(self, code):
        """Return the literal core of width ell + count(1) + L*count(L)."""
        return self.encode_chain(code)[0]

    def _unshift_once(self, word):
        second = _image(word, self.base)
        if len(second) < 3 or second[0] != self.base - 1 or second[-1] != 0:
            raise ValueError("word is not a shifted returning core")
        previous = second[1:-1]
        if _image(previous, self.base) != word:
            raise ValueError("word has no valid preceding core")
        return previous

    def decode(self, digits):
        """Recover the unique composition code, rejecting malformed words.

        Parsing is iterative. A final literal re-encoding check also rules
        out accidental matches in words outside the certified language.
        """
        try:
            original = tuple(digits)
        except TypeError as error:
            raise ValueError("a nonempty base-digit sequence is required") from error
        if not original or any(isinstance(d, bool) or not isinstance(d, int)
                               or not 0 <= d < self.base for d in original):
            raise ValueError("a nonempty base-digit sequence is required")
        current, parts = original, []
        while True:
            previous_width = len(current)
            exponent = 0
            while len(current) >= 3 and current[0] == self.base - 1 and current[-1] == 0:
                current, exponent = current[1:-1], exponent + 2
            if current[-1] == self.F[-1]:
                current = self._unshift_once(current)
                exponent += 1
            if current[-1] != self.W[-1]:
                raise ValueError("word has no primitive core normal form")
            parts.append("1" * exponent)
            if current == self.W:
                break
            if current[:self.ell] != self.W:
                raise ValueError("primitive core has an invalid source prefix")
            pos = self.ell
            while pos < len(current) and current[pos] == 0:
                pos += 1
            run = pos - self.ell
            if run >= 1 and current[pos:pos + len(self.barF)] == self.barF:
                middle, units, kind = self.barF, 2 * (run - 1), "I"
            elif run >= 2 and current[pos:pos + len(self.barW)] == self.barW:
                middle, units, kind = self.barW, 2 * (run - 2) + 1, "II"
            else:
                raise ValueError("primitive core has an invalid run or complement block")
            prefix = self.W + (0,) * run + middle
            suffix = (self.base - 1,) * run + self.W
            parts.append("L" + "1" * units)
            if current == prefix + suffix:
                break
            prefix += (self.base - 1,)
            suffix = (0,) + middle + suffix
            if (len(current) <= len(prefix) + len(suffix)
                    or current[:len(prefix)] != prefix or current[-len(suffix):] != suffix):
                raise ValueError("primitive core has an invalid wrapper")
            inner = current[len(prefix):-len(suffix)]
            current = inner if kind == "I" else self._unshift_once(inner)
            if len(current) >= previous_width:
                raise ValueError("wrapper did not decrease the core width")
            parts.append("L")
        code = "".join(parts)
        if self.encode(code) != original:
            raise ValueError("word does not match its reconstructed composition code")
        return code
