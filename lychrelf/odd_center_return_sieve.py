"""Arithmetic necessary edges for the D4 stationary-center return graph.

The structural hypotheses are proved separately; these functions do not
establish that a base has a positive, single-critical stationary reference.
See docs/odd-center-return-arithmetic.md for the conditional theorem.
"""
from math import gcd


def parameters(base, pairs):
    """Validate the arithmetic domain, not the structural D4 premises."""
    if type(base) is not int or base < 7 or base % 4 != 3:
        raise ValueError('base must be 2*m+1 with odd m >= 3')
    if type(pairs) is not int or pairs < 3:
        raise ValueError('at least three stationary pairs are required')
    m = base // 2
    if gcd(3, m) != 1:
        raise ValueError('the single-critical arithmetic requires gcd(3,m)=1')
    return m, pow(4, 2*pairs, m)


def odd_label(residue, modulus):
    """Unique odd representative in 1,...,2*m-1 for an odd modulus m."""
    residue %= modulus
    return residue if residue % 2 else residue + modulus


def forced_target(base, pairs, label):
    """Return the sole possible target label; this does not assert an edge."""
    m, multiplier = parameters(base, pairs)
    if type(label) is not int or not 1 <= label < 2*m or label % 2 != 1:
        raise ValueError('the source label must be odd and in 1,...,2*m-1')
    residue = (multiplier*label + (multiplier-1)*pow(3, -1, m)) % m
    return odd_label(residue, m)


def arithmetic_cycles(base, pairs):
    """Partition all center labels into cycles of the necessary permutation."""
    m, multiplier = parameters(base, pairs)
    offset = (multiplier-1)*pow(3, -1, m) % m
    unseen = set(range(m))
    cycles = []
    for label in range(1, 2*m, 2):
        start = label % m
        if start not in unseen:
            continue
        cycle, current = [], start
        while current in unseen:
            unseen.remove(current)
            cycle.append(odd_label(current, m))
            current = (multiplier*current+offset) % m
        if current != start:
            raise AssertionError('the affine map was not a permutation')
        cycles.append(tuple(cycle))
    return tuple(cycles)


def uncovered_cycles(base, pairs, absent_labels):
    """Potential cycles remaining after independently certified absent edges.

    The caller must supply actual nonedges, not a finite-horizon survival
    guess. This routine checks coverage only and does not verify witnesses.
    """
    absent = set(absent_labels)
    m, _ = parameters(base, pairs)
    if any(type(t) is not int or not 1 <= t < 2*m or t % 2 != 1 for t in absent):
        raise ValueError('invalid absent-edge label')
    return tuple(cycle for cycle in arithmetic_cycles(base, pairs)
                 if absent.isdisjoint(cycle))


def path_bound(base, pairs, absent_labels):
    """Exact longest path in the containing permutation with listed cuts.

    Return None if a whole arithmetic cycle remains. If every cycle is cut,
    this is an upper bound on the true return graph's longest path. More
    unreported nonedges can only shorten it.
    """
    absent = set(absent_labels)
    if uncovered_cycles(base, pairs, absent):
        return None
    longest = 0
    for cycle in arithmetic_cycles(base, pairs):
        cut = next(i for i, label in enumerate(cycle) if label in absent)
        run = 0
        for step in range(1, len(cycle)+1):
            label = cycle[(cut+step) % len(cycle)]
            if label in absent:
                longest = max(longest, run)
                run = 0
            else:
                run += 1
    return longest
