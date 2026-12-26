"""Count cyclic endpoint schedules with the bounds from universal-exterior-growth.md."""
from collections import Counter
from math import gcd

from scripts.return_seeds import check


def segment_maps(base):
    """Predecessor of a sum just after the next overflow, or zero."""
    seen = {}
    for start in range(1, base+1):
        layer = {start}
        for size in range(1, base.bit_length()+2):
            ordinary = set()
            for q in layer:
                for h in (0, 1):
                    carry, digit = divmod(q+h, base)
                    lo = q % base
                    if carry:
                        check(seen.setdefault((size, 1+lo), start) == start, "not a function")
                    else:
                        ordinary.add(digit+lo)
            layer = ordinary
        check(not layer, "longer segment")
    return [tuple(seen.get((size, t), 0) for t in range(base+1))
            for size in range(1, base.bit_length()+2)]


def fixed_power(mapping, k):
    for start in range(1, len(mapping)):
        x = start
        for _ in range(k):
            x = mapping[x]
        if x == start:
            return True
    return False


def count_schedules(through, base=7, first=3):
    """Burnside on the g gaps, independent of the native necklace recursion."""
    check(base in (7, 10), "unsupported growth bounds")
    limit = base.bit_length()
    segments = segment_maps(base)
    cur = {(0, tuple(range(base+1))): 1}
    out = Counter()
    phi = [sum(gcd(i, k) == 1 for i in range(1, k+1)) for k in range(through+1)]
    for g in range(1, through//2+1):
        step = Counter()
        for (p, r), multiplicity in cur.items():
            for n, s in enumerate(segments, 1):
                h = tuple(r[t] for t in s)
                if any(h) and p+n <= through:
                    step[p+n, h] += multiplicity
        cur = step
        for (p, r), multiplicity in cur.items():
            if 2*g <= p <= limit*g:
                for k in range(1, through//p+1):
                    if k*p >= first and fixed_power(r, k):
                        out[p*k, g*k] += multiplicity*phi[k]
    check(all(n % g == 0 for (_, g), n in out.items()), "fractional schedule count")
    return {(p, g): out[p, g]//g for p in range(first, through+1)
            for g in range((p+limit-1)//limit, p//2+1)}
