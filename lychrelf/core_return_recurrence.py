"""At most four inward successors for exact core returns in every base.

States and edges use the convention of scripts/core_return_automaton.py.
The digit-difference proof and exceptional cases are documented in
docs/core-return-recurrence.md. No digit search is needed.
"""


def initial_states(base):
    """The four exceptional-boundary states in any integer base >= 2."""
    _check_base(base)
    middle = (base - 1) // 2
    quarters = {(middle // 2 + 1, middle + bit, 1, middle % 2,
                 0, bit, 1, (base - 1) % 2, 1, 0) for bit in (0, 1)}
    return {
        (0, base - 1, 0, 1, 1, 0, 0, 1, 1, 0),
        ((base + 1) // 2, base - 1, 1, 1 - base % 2, 1, 0, 0, 1, 1, 0),
    } | quarters


def _check_base(base):
    if isinstance(base, bool) or not isinstance(base, int) or base < 2:
        raise ValueError("the recurrence requires an integer base >= 2")


def inward_edges(base, state):
    """Return all (target, low digit, high digit, even-center flag) edges.

    This applies to every digit/carry state, not only reachable states.
    All arithmetic is exact; there are at most four output edges.
    """
    _check_base(base)
    if (len(state) != 10
            or not all(isinstance(d, int) and not isinstance(d, bool)
                       and 0 <= d < base for d in state[:2])
            or not all(isinstance(bit, int) and bit in (0, 1) for bit in state[2:])):
        raise ValueError("invalid folded digit/carry state")
    p, t, cl, cr, dl, dr, el, er, hl, hr = state
    maximum = base - 1
    difference = p - hl
    if difference == -1:
        h_choices = [(1, hr)]
    elif difference == maximum:
        h_choices = [(0, hr)]
    else:
        h_choices = [(hr, bit) for bit in (0, 1)]

    result = set()
    for hnl, hnr in h_choices:
        y_sum = difference + base * hnl
        high = y_sum + hnr - base * hr
        e_choices = [er]
        if y_sum == maximum and el != er:
            e_choices.append(1 - er)
        for enl in e_choices:
            enr = (y_sum - el + base * (enl + er)) % 2
            fl = (y_sum - el - enr + base * (enl + er)) // 2 - t
            yl, yr = fl + t + el - base * enl, fl + t + enr - base * er
            if not all(0 <= digit <= maximum for digit in (fl, yl, yr)):
                continue
            delta = fl - dl
            dnl = 1 if delta == -1 else 0 if delta == maximum else dr
            z_sum = delta + base * dnl
            c_choices = [cr]
            if z_sum == maximum and cl != cr:
                c_choices.append(1 - cr)
            d_choices = [dr] if z_sum == maximum else (0, 1)
            for cnl in c_choices:
                cnr = (z_sum - cl + base * (cnl + cr)) % 2
                low = (z_sum - cl - cnr + base * (cnl + cr)) // 2 - high
                zl = low + high + cl - base * cnl
                zr = low + high + cnr - base * cr
                if not all(0 <= digit <= maximum for digit in (low, zl, zr)):
                    continue
                for dnr in d_choices:
                    fr = z_sum + dnr - base * dr
                    if not 0 <= fr <= maximum:
                        continue
                    target = (low, fr, cnl, cnr, dnl, dnr, enl, enr, hnl, hnr)
                    even = (low == high and cnl == cr and cnr == cl
                            and dnl == dr and dnr == dl
                            and enl == enr and hnl == hnr)
                    result.add((target, low, high, even))
    assert len(result) <= 4
    return result


def odd_center(base, state):
    """Check the unpaired middle column, including its width constraint."""
    p, t, cl, cr, dl, dr, el, er, hl, hr = state
    middle_y = 2 * t + el - base * er
    return (cl == cr and dl == dr and 0 <= middle_y < base
            and 2 * middle_y + hl - base * hr == p)
