"""Exact at-most-two predecessor recurrence for palindromic core states.

This is the inverse relation, not an assertion of a unique predecessor.
The proof and the source property of nonzero boundary states are in
docs/palindromic-core-positive-search.md.
"""


def palindromic_predecessors(base, target):
    if isinstance(base, bool) or not isinstance(base, int) or base < 2:
        raise ValueError("the inverse recurrence requires an integer base >= 2")
    if (len(target) != 10
            or not all(isinstance(digit, int) and not isinstance(digit, bool)
                       and 0 <= digit < base for digit in target[:2])
            or not all(bit in (0, 1) for bit in target[2:])
            or target[-2] == target[-1]):
        raise ValueError("invalid palindromic folded state")
    x, fr, cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = target
    maximum = base - 1
    delta = fr - dnr
    dr = 1 if delta == -1 else 0 if delta == maximum else dnl
    z_sum = delta + base * dr
    right_choices = [cnl]
    if z_sum == maximum and cnl != cnr:
        right_choices.append(1 - cnl)
    left_choices = [dnl] if z_sum == maximum else (0, 1)
    hl, hr, er = hnr, hnl, enl

    result = set()
    for cr in right_choices:
        # In odd bases the exceptional c choice changes this parity.
        cl = (z_sum - cnr + base * (cnl + cr)) % 2
        numerator = z_sum - cl - cnr + base * (cnl + cr)
        assert numerator % 2 == 0
        p = numerator // 2 - x
        if not 0 <= p <= maximum:
            continue
        zl, zr = x + p + cl - base * cnl, x + p + cnr - base * cr
        y_sum = p - hl + base * hr
        if (not all(0 <= digit <= maximum for digit in (zl, zr))
                or not 0 <= y_sum <= 2 * maximum):
            continue
        el = (y_sum - enr) % 2
        for dl in left_choices:
            fl = z_sum + dl - base * dnl
            t = (y_sum - el - enr) // 2 + base * er - fl
            yl, yr = fl + t + el - base * enl, fl + t + enr - base * er
            if all(0 <= digit <= maximum for digit in (fl, t, yl, yr)):
                result.add((p, t, cl, cr, dl, dr, el, er, hl, hr))
    assert len(result) <= 2
    return result
