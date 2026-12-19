"""Finite fixed-context certificates for exact four-step returning cores.

All words retain their stated width, including leading zeros. A context
acts as L (b-1) X 0 R and certifies every valid same-base source chain.
"""

from dataclasses import dataclass, field


def _number(word, base):
    value = 0
    for digit in word:
        value = base * value + digit
    return value


def _digits(value, width, base):
    if not 0 <= value < base ** width:
        raise ValueError("context update exceeds its fixed width")
    digits = [0] * width
    for index in range(width - 1, -1, -1):
        value, digits[index] = divmod(value, base)
    return tuple(digits)


def _word(word, base):
    word = tuple(word)
    if any(isinstance(d, bool) or not isinstance(d, int)
           or not 0 <= d < base for d in word):
        raise ValueError("words must contain integer digits in the stated base")
    return word


def validate_core_chain(chain, base):
    """Check all four equations and domains, without canonicalizing words."""
    if isinstance(base, bool) or not isinstance(base, int) or base < 2:
        raise ValueError("the base must be an integer at least two")
    words = tuple(_word(word, base) for word in chain)
    if len(words) != 4 or not words[0]:
        raise ValueError("a nonempty four-phase core chain is required")
    width = len(words[0])
    if tuple(map(len, words)) != (width, width + 1, width + 1, width + 2):
        raise ValueError("incorrect source phase widths")
    targets = words[1:] + ((base - 1,) + words[0] + (0,),)
    for phase, (word, target) in enumerate(zip(words, targets)):
        value, reverse = _number(word, base), _number(word[::-1], base)
        image = (value + base * reverse + base - 1 - base ** len(word)
                 if phase % 2 == 0 else value + reverse + 1)
        if image != _number(target, base):
            raise ValueError("source chain does not satisfy all four core equations")
    return words


@dataclass(frozen=True)
class CoreContext:
    """A checked source-independent context; invalid certificates raise.

``phase_pairs`` includes the final closing pair, so it has five entries.
The empty L,R pair is padding, which increases width by two and is not
the identity operation. Composition means self outside the supplied inner
context; the context half-widths add.
"""

    base: int
    left: tuple
    right: tuple
    phase_pairs: tuple = field(init=False)

    def __post_init__(self):
        base = self.base
        if isinstance(base, bool) or not isinstance(base, int) or base < 2:
            raise ValueError("the base must be an integer at least two")
        left, right = _word(self.left, base), _word(self.right, base)
        if len(left) != len(right):
            raise ValueError("left and right contexts must have equal widths")
        object.__setattr__(self, "left", left)
        object.__setattr__(self, "right", right)
        width, maximum = len(left) + 1, base - 1
        power = base ** width
        pairs = [(left + (maximum,), (0,) + right)]
        for phase in range(4):
            A, B = pairs[-1]
            a, c = _number(A, base), _number(B, base)
            ar, cr = _number(A[::-1], base), _number(B[::-1], base)
            if phase % 2 == 0:
                following_a, remainder = divmod(a + base * cr + 1 - power, base)
                if remainder:
                    raise ValueError("raw context update is not integral")
                following_c = c + base * ar + maximum - maximum * power
            else:
                following_a = a + cr
                following_c = c + ar + 1 - power
            pairs.append((_digits(following_a, width, base),
                          _digits(following_c, width, base)))
        if pairs[-1] != ((maximum,) + left, right + (0,)):
            raise ValueError("context does not close after four half-steps")
        object.__setattr__(self, "phase_pairs", tuple(pairs))

    @property
    def half_width(self):
        return len(self.left) + 1

    def apply(self, chain):
        """Wrap a valid chain, verifying the source's equations first."""
        chain = validate_core_chain(chain, self.base)
        return tuple(A + word + B
                     for (A, B), word in zip(self.phase_pairs, chain))

    def compose(self, inner):
        """Return self(inner(X)); this operation is associative."""
        if not isinstance(inner, CoreContext) or self.base != inner.base:
            raise ValueError("composition requires a context in the same base")
        return CoreContext(self.base,
                           self.left + (self.base - 1,) + inner.left,
                           inner.right + (0,) + self.right)


BASE146_LEFT = (36, 82, 112, 49, 55, 72)
BASE146_RIGHT = (72, 55, 50, 111, 81, 37)
