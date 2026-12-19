"""An exact opposite-pair-sum quotient of last-digit-one core plateaus."""

from dataclasses import dataclass


def radial_sums(word):
    """Opposite digit sums, outside inward; an odd center counts twice."""
    return tuple(word[i]+word[-1-i] for i in range((len(word)+1)//2))


def expand_sums(radial, width, base):
    if isinstance(base, bool) or not isinstance(base, int) or base < 3:
        raise ValueError("an integer base at least three is required")
    if isinstance(width, bool) or not isinstance(width, int) or width < 0:
        raise ValueError("a nonnegative integer width is required")
    if len(radial) != (width+1)//2:
        raise ValueError("the radial length must match the fixed width")
    if any(isinstance(s, bool) or not isinstance(s, int) or not 0 <= s <= 2*base-2 for s in radial):
        raise ValueError("opposite sums must be integers in [0,2b-2]")
    if width % 2 and radial[-1] % 2:
        raise ValueError("an odd center must be twice a digit")
    return tuple(radial)+tuple(radial[-2::-1] if width % 2 else radial[::-1])


@dataclass(frozen=True)
class RadialStep:
    continues: bool
    output_digits: tuple[int, ...]
    next_radial: tuple[int, ...] | None
    first_boundaries: tuple[int, ...]
    second_boundaries: tuple[int, ...]


def radial_step(radial, width, base):
    """Map W=bV+1 using only V's width and opposite-pair sums.

Output digits include the original last digit's successor. Carry
arrays include their initial boundary bits c_0=1 and d_0=0. Exiting
steps have no compressed second carry array. All output widths stay
fixed; no normalization removes padding for these inputs.
"""
    sums = expand_sums(radial, width, base)
    first, h = [1], []
    for total in sums:
        carry, digit = divmod(total+first[-1], base)
        h.append(digit)
        first.append(carry)
    if first[-1]:
        # H=b**width+J, and F=b**(width+1)+b(J+R(J))+2.
        carry, following = 0, []
        for low, high in zip(h, reversed(h)):
            carry, digit = divmod(low+high+carry, base)
            following.append(digit)
        following.append(carry+1)
        return RadialStep(False, tuple([2]+following), None, tuple(first), ())
    intermediate = [2*sums[i]+first[i]+first[width-1-i]
                    -base*(first[i+1]+first[width-i]) for i in range(width)]
    second, following = [0], []
    for total in intermediate:
        carry, digit = divmod(total+second[-1], base)
        following.append(digit)
        second.append(carry)
    following.append(second[-1])
    next_sums = []
    for i in range((width+2)//2):
        if i == 0:
            value = intermediate[0]-base*second[1]+second[width]
        else:
            value = (intermediate[i]+intermediate[i-1]+second[i]+second[width-i]
                     -base*(second[i+1]+second[width-i+1]))
        next_sums.append(value)
    return RadialStep(True, tuple([1]+following), tuple(next_sums), tuple(first), tuple(second))


def entering_high_carry(radial, width, base):
    """First-addition carry c_(m-1) when the outer pair kills carries.

Return its bit and the first decisive inner radial depth. An entirely
critical interior propagates the already killed carry zero.
"""
    expand_sums(radial, width, base)
    if width < 2 or not radial or radial[0] > base-2:
        raise ValueError("width at least two and an outer sum below b-1 are required")
    for depth, pair_sum in enumerate(radial[1:], 1):
        if pair_sum != base-1:
            return int(pair_sum >= base), depth
    return 0, None


def stable_inner_targets(base, u, deeper_carry):
    """Possible next U within a stable boundary when U>=4.

This is a relaxation: the supplied deeper carry bit is not asserted
to be reachable. A critical second-addition sum retains both possible
incoming interior carries.
"""
    if base < 6 or not 4 <= u <= base or deeper_carry not in (0, 1):
        raise ValueError("base >=6, U in [4,b], and a carry bit are required")
    k = 2*(u-4)+deeper_carry
    if k == base-1:
        return (0, 1)
    return (k+1-(base-1)*((k+1)//base),)
