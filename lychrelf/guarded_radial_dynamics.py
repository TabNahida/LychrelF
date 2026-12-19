"""Exact local Q updates when both reversal additions avoid neutral sums.

An input of r genuine disjoint radial pairs describes every retained word
of width at least 2*r having those pairs. A certified update gives its
first r-1 output pairs for every interior completion. A neutral guard
failure means unknown, not an undefined Q map.
"""
from dataclasses import dataclass
from typing import Optional


@dataclass(frozen=True)
class RadialUpdate:
    status: str
    output: Optional[tuple[int, ...]] = None
    first_addition_sums: tuple[int, ...] = ()
    obstruction_stage: Optional[str] = None
    obstruction_index: Optional[int] = None


def guarded_radial_step(pair_sums, base):
    """Certify one Q step from r>=2 pairs, using one pair of lookahead.

    The returned status is 'certified', 'first_sum_overflow', or
    'needs_interior'. The last is deliberately not a termination claim.
    The caller must supply genuine disjoint pairs, not a doubled center.
    The arithmetic is valid in every integer base >=2.
    """
    if type(base) is not int or base < 2:
        raise ValueError('base must be an integer at least two')
    pairs = tuple(pair_sums)
    if len(pairs) < 2:
        raise ValueError('at least two genuine radial pairs are required')
    if any(type(a) is not int or not 0 <= a <= 2*base-2 for a in pairs):
        raise ValueError('radial sums must be integers in 0,...,2*base-2')
    if pairs[0] >= base:
        return RadialUpdate('first_sum_overflow', obstruction_stage='source', obstruction_index=0)
    for j, a in enumerate(pairs):
        if a == base-1:
            return RadialUpdate('needs_interior', obstruction_stage='source', obstruction_index=j)
    h = [int(a >= base) for a in pairs]
    first = [2*pairs[0]+h[1]]
    first.extend(2*pairs[j]-2*base*h[j]+h[j-1]+h[j+1]
                 for j in range(1, len(pairs)-1))
    for j, u in enumerate(first):
        if u == base-1:
            return RadialUpdate('needs_interior', first_addition_sums=tuple(first),
                                obstruction_stage='first_sum', obstruction_index=j)
    folded = [u-(base-1)*int(u >= base) for u in first]
    output = (folded[0]+1,)+tuple(folded[j]+folded[j-1] for j in range(1, len(folded)))
    return RadialUpdate('certified', output, tuple(first))


def guarded_radial_iterate(pair_sums, base, steps):
    """Propagate a certified cone, consuming one input pair per time step.

    Return (last_prefix, records). An unresolved or overflowing step ends
    propagation with its explicit status in records; the returned prefix
    then describes the last certified state, not the requested final time.
    """
    if type(steps) is not int or steps < 1:
        raise ValueError('steps must be a positive integer')
    current = tuple(pair_sums)
    if len(current) < steps+1:
        raise ValueError('one final pair and one lookahead pair per step are required')
    records = []
    for _ in range(steps):
        record = guarded_radial_step(current, base)
        records.append(record)
        if record.status != 'certified':
            break
        current = record.output
    return current, tuple(records)
