"""Unbounded affine obligations for the complete second-layer pulse theorem."""
from itertools import product
from .odd_noncritical_growth import integer_witness


def add(*rows): return tuple(map(sum, zip(*rows)))
def mul(n, row): return tuple(n*x for x in row)
def scalar(n): return (0, 0, n)
def sub(a, b): return add(a, mul(-1, b))
def equal(a, b):
    difference = sub(a, b)
    return [difference, mul(-1, difference)]


def reference(c, d, dd):
    m, k = (2, 0, 0), (0, 1, 0)
    b = add(mul(2, m), scalar(1))
    kp = add(mul(1+d, b), mul(-2, k), scalar(-1+c-2*dd))
    def interval(a, z, value):
        low = scalar(0) if (a, z) == (0, 0) else scalar(2) if (a, z) == (1, 0) else m
        high = m if z == 0 else add(mul(2, m), scalar(-2 if a == 0 else 0))
        return [sub(value, low), sub(high, value)]
    return m, b, add(k, scalar(d-c)), add(kp, scalar(dd-d)), [
        sub(m, scalar(4)), *interval(c, d, k), *interval(d, dd, kp)]


def symbolic_certificate():
    modes, constructive, violations = [], [], 0
    for label, c, d, dd, bit in product(('U', 'N', 'P'), (0, 1), (0, 1), (0, 1), (0, 1)):
        if label == 'N' and c == d or label == 'P' and c != d:
            continue
        m, b, r, rr, rows = reference(c, d, dd)
        h = 0 if label == 'U' else 2*c-1
        hh = bit+d-1-h
        if hh not in (-1, 0, 1):
            continue
        if label == 'P': rows += equal(r, m)
        for rho in (add(r, mul(h, m)), add(rr, mul(hh, m))):
            rows += [rho, sub(add(b, scalar(-1)), rho)]
        extras = []
        if label == 'N':
            kind = 'N' if d != dd else 'impossible'
            if kind == 'impossible': extras.append([])
        elif label == 'P':
            kind = 'U' if hh == 0 else 'T'
            if dd != c: extras.append([])
            error = sub(rr, mul(2*c, m))
            extras.extend([[add(mul(sign, error), scalar(-1))] for sign in (-1, 1)])
        else:
            kind = 'U' if hh == 0 else 'N' if d != dd else 'P'
            if kind == 'P':
                error = sub(rr, m)
                extras.extend([[add(mul(sign, error), scalar(-1))] for sign in (-1, 1)])
        for extra in extras:
            assert integer_witness(rows+extra) is None
        violations += len(extras)
        modes.append({'id': [label, c, d, dd, bit], 'target_mode': kind,
                      'integer_witness': integer_witness(rows), 'excluded_systems': len(extras)})
    for c, d, dd, selected in product((0, 1), repeat=4):
        m, b, _, rr, rows = reference(c, d, dd)
        if selected:
            if d != dd: continue
            rows += equal(rr, m)
        h = 2*d-1 if selected else 0
        rho = add(rr, mul(h, m))
        numerator = add(rho, scalar(-c-dd), mul(2*d, b), add(b, scalar(-1)))
        assert all(value % 2 == 0 for value in numerator)
        x = tuple(value//2 for value in numerator)
        u, v = add(x, scalar(c), mul(-d, b)), add(x, scalar(dd), mul(-d, b))
        obligations = [x, sub(add(mul(2, b), scalar(-2)), x)]
        for digit in (u, v, rho): obligations += [digit, sub(add(b, scalar(-1)), digit)]
        for obligation in obligations:
            assert integer_witness(rows+[add(mul(-1, obligation), scalar(-1))]) is None
        violations += len(obligations)
        constructive.append({'id': [c, d, dd, selected], 'integer_witness': integer_witness(rows),
                             'excluded_systems': len(obligations)})
    return {'mode_cases': modes, 'constructive_cases': constructive,
            'excluded_unbounded_systems': violations,
            'parameter_scope': 'all even m>=4, b=2m+1; stationary-positive hypothesis used globally',
            'finite_base_sampling_used_as_proof': False}
