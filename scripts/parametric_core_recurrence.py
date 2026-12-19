"""Exact symbolic successor elimination for a variable even base.

Reuse the frozen affine/domain representation and center predicates.
Eliminate impossible carry choices layer by layer instead of enumerating
all 256 carry assignments. The emitted domains retain exact integrality.
"""

from parametric_core_bases import BASE


def digit_domain(domain, *expressions):
    for expression in expressions:
        if domain is None:
            return None
        domain = domain.digit(expression)
    return domain


def pair_carries(domain, total, incoming_low, incoming_high):
    """The ordinary outgoing-low carry, plus the exact extreme exception."""
    yield incoming_high, domain
    if incoming_low != incoming_high:
        exceptional = domain.zero(total-BASE+1)
        if exceptional is not None:
            yield 1-incoming_high, exceptional


def transitions(state, domain):
    p, t, cl, cr, dl, dr, el, er, hl, hr = state
    for hnl in (0, 1):
        sy = p-hl+BASE*hnl
        for hnr in (0, 1):
            high = sy+hnr-BASE*hr
            hdom = domain.digit(high)
            if hdom is None:
                continue
            for enl, edom in pair_carries(hdom, sy, el, er):
                for enr in (0, 1):
                    fl = (sy-el-enr+BASE*(enl+er))/2-t
                    fdom = edom.integral(fl)
                    if fdom is None:
                        continue
                    yl, yr = fl+t+el-BASE*enl, fl+t+enr-BASE*er
                    fdom = digit_domain(fdom, fl, yl, yr)
                    if fdom is None:
                        continue
                    for dnl in (0, 1):
                        sz = fl-dl+BASE*dnl
                        for dnr in (0, 1):
                            fr = sz+dnr-BASE*dr
                            ddom = fdom.digit(fr)
                            if ddom is None:
                                continue
                            for cnl, cdom in pair_carries(ddom, sz, cl, cr):
                                for cnr in (0, 1):
                                    low = (sz-cl-cnr+BASE*(cnl+cr))/2-high
                                    final = cdom.integral(low)
                                    if final is None:
                                        continue
                                    zl, zr = low+high+cl-BASE*cnl, low+high+cnr-BASE*cr
                                    final = digit_domain(final, low, zl, zr)
                                    if final is None:
                                        continue
                                    target = (low, fr, cnl, cnr, dnl, dnr,
                                              enl, enr, hnl, hnr)
                                    even = None
                                    if ((cnl, cnr) == (cr, cl) and (dnl, dnr) == (dr, dl)
                                            and enl == enr and hnl == hnr):
                                        even = final.zero(low-high)
                                    yield target, final, low, high, even
