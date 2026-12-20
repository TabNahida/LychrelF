#!/usr/bin/env python3
"""Count the convention change through A over bases 2 to B inclusive."""
from argparse import ArgumentParser
from collections import Counter
from math import isqrt


def divisor_sum(n):
    """Number of ordered positive pairs (i,j) with ij <= n."""
    r = isqrt(n)
    return 2*sum(n//i for i in range(1, r+1)) - r*r


def boundary(bound, length):
    """Count exceptional products aj = length, j >= 3 odd, up to bound."""
    size = ((bound+1)//((2 << length)+1-bound)).bit_length()-1

    def admit(a):
        j = length//a
        return a <= size and j >= 3 and j % 2 == 1

    count = 0
    for a in range(1, isqrt(length)+1):
        j, r = divmod(length, a)
        if r == 0:
            count += admit(a)
            if a != j:
                count += admit(j)
    return count


def total(bound):
    """Exact prefix sum with O(sqrt(log B)) integer operations."""
    if bound < 2:
        raise ValueError("bound must be at least two")
    length = bound.bit_length()-1
    n = length-1
    h = (bound+1)//4
    even = bound//2 - length
    one = 5*((bound+3)//8) + 10*((bound-1)//8)
    three = 7*h - h.bit_count()
    mersenne = 3*((bound+1).bit_length()-2) + (bound >= 3)
    smaller = divisor_sum(n) - divisor_sum(n//2) - n
    return even + one + three - mersenne - smaller - boundary(bound, length)


def histogram(bound):
    """Exact multiplicities of G among bases 2,...,bound with O(log B) operations."""
    if bound < 2:
        raise ValueError("bound must be at least two")
    l = bound.bit_length()-1
    h = Counter({0: l, 1: bound//2-l, 5: (bound+3)//8, 10: (bound-1)//8})
    for k in range(2, (bound+1).bit_length()):
        a = k-1
        count = (((bound+1) >> k)+1)//2
        j, r = divmod(l, a)
        exc = max(0, (((l-1)//a)-1)//2)
        if r == 0 and j >= 3 and j % 2 == 1:
            # Compare directly with the exceptional base on this boundary.
            t = ((1 << l)+1)//((1 << a)+1)
            exc += ((t << k)-1 <= bound)
        h[k+1-(k == 2)] += 1
        h[k+3] += exc
        h[k+4] += count-1-exc
    if min(h.values()) < 0 or sum(h.values()) != bound-1:
        raise ArithmeticError("invalid distribution")
    return {i: h[i] for i in sorted(h) if h[i]}


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("bound", type=int)
    p.add_argument("--histogram", action="store_true")
    args = p.parse_args()
    print("Sum", total(args.bound))
    if args.histogram:
        for value, count in histogram(args.bound).items():
            print(value, count)
