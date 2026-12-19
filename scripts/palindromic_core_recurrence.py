"""At most two exact inward successors for any palindromic folded state.

The recurrence is valid in every even base, for arbitrary digit/carry
states with unequal h carries, including states not reachable from an
outer boundary. Its proof is in docs/palindromic-core-recurrence.md.
"""


def palindromic_edges(base, state):
    """Return the complete palindromic successor set without carry search.

    The result format matches independent_edges in the independent core
    automaton validator: (target, low digit, high digit, even acceptance).
    The caller supplies digits p,t and six carry bits followed by unequal
    h bits, in the order (p,t,cL,cR,dL,dR,eL,eR,hL,hR).
    """
    if isinstance(base, bool) or not isinstance(base, int) or base < 2 or base % 2:
        raise ValueError("the compact recurrence requires an even base >= 2")
    if (len(state) != 10 or not all(0 <= digit < base for digit in state[:2])
            or not all(bit in (0, 1) for bit in state[2:])
            or state[-2] == state[-1]):
        raise ValueError("invalid palindromic folded state")
    p, t, cl, cr, dl, dr, el, er, hl, hr = state
    maximum = base - 1
    y_sum = p - hl + base * hr
    if not 0 <= y_sum <= 2 * maximum:
        return set()

    # y_sum cannot equal maximum. Thus e'_L = e_R, and its opposite
    # incoming carry is forced by parity before the f digit is recovered.
    enl = er
    enr = (y_sum - el) % 2
    fl = (y_sum - el - enr) // 2 + base * er - t
    if not 0 <= fl <= maximum:
        return set()
    yl, yr = fl + t + el - base * enl, fl + t + enr - base * er
    if not all(0 <= digit <= maximum for digit in (yl, yr)):
        return set()

    difference = fl - dl
    if difference == -1:
        dnl = 1
    elif difference == maximum:
        dnl = 0
    else:
        dnl = dr
    z_sum = difference + base * dnl
    cnr = (z_sum - cl) % 2
    left_choices = [cr]
    if z_sum == maximum and cl != cr:
        left_choices.append(1 - cr)
    right_choices = [dr] if z_sum == maximum else [0, 1]

    result = set()
    for cnl in left_choices:
        numerator = z_sum - cl - cnr + base * (cnl + cr)
        assert numerator % 2 == 0
        x = numerator // 2 - p
        if not 0 <= x <= maximum:
            continue
        zl, zr = x + p + cl - base * cnl, x + p + cnr - base * cr
        if not all(0 <= digit <= maximum for digit in (zl, zr)):
            continue
        for dnr in right_choices:
            fr = z_sum + dnr - base * dr
            if 0 <= fr <= maximum:
                target = (x, fr, cnl, cnr, dnl, dnr, enl, enr, hr, hl)
                result.add((target, x, p, False))
    assert len(result) <= 2
    return result
