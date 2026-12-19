"""Exact fixed-width dynamics of normalized cores whose last digit is one.

Digits are least significant first, including every leading zero.
The compressed word is V in W = b V + 1; it may be empty.
"""

from dataclasses import dataclass


def _validate(word, base):
    if isinstance(base, bool) or not isinstance(base, int) or base < 3:
        raise ValueError("an integer base at least three is required")
    if any(isinstance(d, bool) or not isinstance(d, int) or not 0 <= d < base for d in word):
        raise ValueError("every fixed-width digit must be an integer in the base")


def reverse_add_digits(word, base, increment=0):
    """Return width+1 digits and all outgoing column carries."""
    output, carries, carry = [], [], increment
    for low, high in zip(word, reversed(word)):
        carry, digit = divmod(low+high+carry, base)
        output.append(digit)
        carries.append(carry)
    output.append(carry)
    return output, carries


def continuation_decision(word, base):
    """Return (continues, first decisive radial depth), or depth None on equality.

The depth indexes opposite pairs of V, not the original word W.
All-critical pairs force exit because the first addition has increment one.
"""
    _validate(word, base)
    for depth in range((len(word)+1)//2):
        pair_sum = word[depth]+word[-1-depth]
        if pair_sum != base-1:
            return pair_sum < base-1, depth
    return False, None


@dataclass(frozen=True)
class PlateauStep:
    continues: bool
    decisive_depth: int | None
    intermediate_digits: tuple[int, ...]
    output_digits: tuple[int, ...]
    first_carries: tuple[int, ...]
    second_carries: tuple[int, ...]


def plateau_step(word, base):
    """Evaluate F(bV+1), retaining its exact width and both carry sequences.

Every input here is in the raw F domain and absorbs zero padding. An
exit changes the last digit to two; it does not assert later termination.
Second carries describe H+R(H), and are supplied only on continuation.
"""
    continues, depth = continuation_decision(word, base)
    intermediate, first = reverse_add_digits(word, base, 1)
    assert continues == (intermediate[-1] == 0)
    if continues:
        following, second = reverse_add_digits(intermediate[:-1], base)
        output = [1]+following
    else:
        raw, _ = reverse_add_digits([0]+intermediate, base, 1)
        assert raw[-1] == 0 and raw[0] == 2
        output, second = raw[:-1], []
    return PlateauStep(continues, depth, tuple(intermediate), tuple(output),
                       tuple(first), tuple(second))


def no_carry_next(coefficients, width):
    """Formal P' = 2(1+x)P + 1 + x**(width-1), without digit carrying."""
    if width < 1 or len(coefficients) != width:
        raise ValueError("a positive fixed polynomial width is required")
    answer = [0]*(width+1)
    for index, coefficient in enumerate(coefficients):
        answer[index] += 2*coefficient
        answer[index+1] += 2*coefficient
    answer[0] += 1
    answer[width-1] += 1
    return answer


def carry_polynomial_rhs(word, base, previous_second, result):
    """Exact polynomial RHS after a previous fixed-width reverse-add output.

The identity assumes the previous reverse-add-output reversal relation;
it holds initially for word [2,0], previous_second [0]. It is an exact
integer coefficient identity, not a reduction modulo the base.
"""
    width = len(word)
    if not result.continues or len(previous_second) != width-1:
        raise ValueError("a continuing step and width-1 previous carry bits are required")
    first = result.first_carries[:-1]
    second = result.second_carries
    combined = [2*e+c for e, c in zip(previous_second, first)]
    reversed_combined = combined[::-1]
    correction = [0]*width
    for index in range(width):
        correction[index] = ((first[index] if index < width-1 else 0)+second[index]
                             -(2*previous_second[index-1] if index else 0))
    answer = no_carry_next(word, width)
    for index, coefficient in enumerate(reversed_combined):
        answer[index] += coefficient
        answer[index+1] -= base*coefficient
    for index, coefficient in enumerate(correction):
        answer[index] -= base*coefficient
        answer[index+1] += coefficient
    return answer


def pump_pairs(base):
    """Candidate L2 pump; certification is provided only for bases 14 and 1634."""
    if base not in (14, 1634):
        raise ValueError("this certificate covers only bases 14 and 1634")
    alternating = [(base-2, base-2), (1, 1)]
    prefix = [(1, 1)]+alternating*(base//2+1)
    loop = alternating*(base+1)
    endings = {"stay": ([(1, 2)], base-3), "exit": ([(base-1, 0)], base-8)}
    return prefix, loop, endings


def pump_word(base, repetitions, branch):
    """Expand one of the two certified families, in least-first digit order."""
    if not isinstance(repetitions, int) or isinstance(repetitions, bool) or repetitions < 0:
        raise ValueError("a nonnegative integer repetition count is required")
    prefix, loop, endings = pump_pairs(base)
    suffix, center = endings[branch]
    pairs = prefix+loop*repetitions+suffix
    return [low for low, _ in pairs]+[center]+[high for _, high in reversed(pairs)]
