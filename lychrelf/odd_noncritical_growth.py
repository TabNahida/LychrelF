"""All-parameter carry invariants for noncritical odd-base Q growth.

Affine expressions use (coefficient of h, coefficient of k, constant),
where m=2h+parity and b=2m+1. The feasibility routine eliminates k
exactly after a finite residue split of h. No finite base cutoff is used.
"""
from itertools import product
from math import lcm


def add(*values):
    return tuple(sum(row[i] for row in values) for i in range(3))


def mul(value, factor):
    return tuple(factor*x for x in value)


def sub(left, right):
    return add(left, mul(right, -1))


def scalar(value):
    return (0, 0, value)


def evaluate(expr, h, k):
    return expr[0]*h+expr[1]*k+expr[2]


def ceildiv(a, b):
    return -((-a)//b)


def integer_witness(constraints):
    """Find an integer (h,k) satisfying every affine expression >=0.

    With h=L*t+r, L divisible by each nonzero k coefficient, every
    rounded bound on k is an integer affine function of t. Comparing
    all lower and upper bounds leaves a one-variable integer interval.
    Empty bounds are allowed, so this is not a bounded-box search.
    """
    modulus = lcm(*(abs(b) for _, b, _ in constraints if b))
    for residue in range(modulus):
        lower, upper, conditions = [], [], []
        for a, b, c in constraints:
            if b > 0:
                lower.append((-a*modulus//b, ceildiv(-a*residue-c, b)))
            elif b < 0:
                upper.append((a*modulus//(-b), (a*residue+c)//(-b)))
            else:
                conditions.append((a*modulus, a*residue+c))
        conditions.extend((u[0]-v[0], u[1]-v[1]) for v in lower for u in upper)
        lo = hi = None
        impossible = False
        for a, c in conditions:
            if a > 0:
                bound = ceildiv(-c, a)
                lo = bound if lo is None else max(lo, bound)
            elif a < 0:
                bound = c//(-a)
                hi = bound if hi is None else min(hi, bound)
            elif c < 0:
                impossible = True
                break
        if impossible or (lo is not None and hi is not None and lo > hi):
            continue
        t = lo if lo is not None else min(0, hi) if hi is not None else 0
        lows, highs = [a*t+c for a, c in lower], [a*t+c for a, c in upper]
        k = max(lows) if lows else min(0, min(highs)) if highs else 0
        h = modulus*t+residue
        assert all(evaluate(row, h, k) >= 0 for row in constraints)
        return h, k
    return None


def equality(expr):
    return [expr, mul(expr, -1)]


def legal_digit(expr, b):
    return [expr, sub(add(b, scalar(-1)), expr)]


def reference_range(c, d, k, m):
    """Ranges in a noncritical root cycle, excluding trap/loop coordinates."""
    lower = m if (c, d) == (0, 1) else add(m, scalar(1)) if (c, d) == (1, 1) else scalar(1)
    upper = m if (c, d) == (1, 0) else add(mul(m, 2), scalar(-1)) if d else add(m, scalar(-1))
    return [sub(k, lower), sub(upper, k)]


def exceptional_offset(c, d, m, b):
    return add(m, scalar(2-2*c), mul(add(b, scalar(1)), -d))


def exceptional_boundary(c, d, k, m):
    if (c, d) == (0, 0):
        return equality(sub(k, add(m, scalar(-1))))
    if (c, d) == (1, 1):
        return equality(sub(k, add(m, scalar(1))))
    return []


def local_cases():
    """Every reference edge, invariant mode, and inward carry-bit choice."""
    for parity, c, d, next_d, changed in product((0, 1), repeat=5):
        m, k = (2, 0, parity), (0, 1, 0)
        b = add(mul(m, 2), scalar(1))
        s = add(mul(b, 1+d), mul(k, -1), scalar(-1-next_d))
        next_k = add(mul(b, 1+d), mul(k, -2), scalar(-1+c-2*next_d))
        common = [add(m, scalar(-4))]
        common += reference_range(c, d, k, m)+reference_range(d, next_d, next_k, m)
        if changed:
            common += exceptional_boundary(c, d, k, m)
        rho = add(k, scalar(d-c))
        if changed:
            rho = add(rho, exceptional_offset(c, d, m, b))
        first_pairs = product((0, 1), repeat=2) if changed else [(c, d)]
        for actual_c, actual_d in first_pairs:
            for e, f, option, C, D, E, F in product((0, 1), repeat=7):
                pending = add(rho, scalar(-e+f))
                output = add(s, mul(m, (2*d-1)*option))
                twice_input = add(output, mul(pending, -1), scalar(-actual_c-D-e), mul(b, C+actual_d+E))
                if any(a % 2 for a in twice_input):
                    # The h and k coefficients are even; an odd constant
                    # excludes this entire parity class of integer inputs.
                    assert twice_input[0] % 2 == twice_input[1] % 2 == 0
                    continue
                symbol = tuple(a//2 for a in twice_input)
                u = add(symbol, scalar(actual_c), mul(b, -C))
                v = add(symbol, scalar(D), mul(b, -actual_d))
                low = add(u, v, scalar(e), mul(b, -E))
                new_pending = add(u, v, scalar(F), mul(b, -f))
                constraints = list(common)+legal_digit(pending, b)
                constraints += [symbol, sub(add(mul(b, 2), scalar(-2)), symbol)]
                for digit in (u, v, low, new_pending):
                    constraints += legal_digit(digit, b)
                assert add(low, pending) == output
                next_changed = bool(changed or option)
                required_rho = add(next_k, scalar(next_d-d))
                if next_changed:
                    required_rho = add(required_rho, exceptional_offset(d, next_d, m, b))
                target_rho = add(new_pending, scalar(E-F))
                identifier = [parity, c, d, next_d, changed, actual_c, actual_d, e, f, option, C, D, E, F]
                yield {'id': identifier, 'constraints': constraints,
                       'target_rho_error': sub(target_rho, required_rho),
                       'target_first_flags_legal': next_changed or (C, D) == (d, next_d),
                       'target_boundary_constraints': exceptional_boundary(d, next_d, next_k, m) if next_changed else [],
                       'input_differences': [sub(symbol, s), sub(symbol, add(s, mul(m, 2*d-1)))],
                       'check_preimage_symbols': not next_changed}


def central_cases():
    """Exact odd middle closure at reference state C(k=m)."""
    for parity, changed in product((0, 1), repeat=2):
        m, x = (2, 0, parity), (0, 1, 0)
        b = add(mul(m, 2), scalar(1))
        rho = add(mul(m, 2 if changed else 1), scalar(-1))
        first_pairs = product((0, 1), repeat=2) if changed else [(1, 0)]
        for c, d in first_pairs:
            for e, f, option in product((0, 1), repeat=3):
                pending = add(rho, scalar(-e+f))
                first = add(mul(x, 2), scalar(c), mul(b, -d))
                low = add(mul(first, 2), scalar(e), mul(b, -f))
                output = m if option else scalar(0)
                constraints = [add(m, scalar(-4))]
                for digit in (x, pending, first, low):
                    constraints += legal_digit(digit, b)
                constraints += equality(sub(add(low, pending), output))
                yield {'id': [parity, changed, c, d, e, f, option], 'constraints': constraints}


def symbolic_certificate():
    """Exhaust all carry choices and refute every invariant violation."""
    counts = {'local_cases': 0, 'feasible_local_cases': 0, 'invariant_violations_checked': 0,
              'preimage_symbol_violations_checked': 0, 'central_closure_cases': 0}
    local_records, central_records = [], []
    for row in local_cases():
        counts['local_cases'] += 1
        constraints = row['constraints']
        witness = integer_witness(constraints)
        violations = []
        if not row['target_first_flags_legal']:
            violations.append([])
        for sign in (-1, 1):
            violations.append([add(mul(row['target_rho_error'], sign), scalar(-1))])
        for bound in row['target_boundary_constraints']:
            violations.append([add(mul(bound, -1), scalar(-1))])
        for extra in violations:
            assert integer_witness(constraints+extra) is None, ('invariant', row['id'], extra, integer_witness(constraints+extra))
            counts['invariant_violations_checked'] += 1
        if row['check_preimage_symbols']:
            for signs in product((-1, 1), repeat=2):
                extra = [add(mul(expr, sign), scalar(-1)) for expr, sign in zip(row['input_differences'], signs)]
                assert integer_witness(constraints+extra) is None, ('input', row['id'])
                counts['preimage_symbol_violations_checked'] += 1
        if witness is not None:
            counts['feasible_local_cases'] += 1
        local_records.append({'id': row['id'], 'integer_witness': witness})
    for row in central_cases():
        assert integer_witness(row['constraints']) is None, ('central', row['id'])
        counts['central_closure_cases'] += 1
        central_records.append(row['id'])
    return {'counts': counts, 'local_case_witnesses': local_records,
            'empty_central_cases': central_records, 'parameter_scope': 'all integers m>=4; b=2m+1',
            'finite_base_sampling_used_as_proof': False}


def finite_controls(maximum_base=1001):
    """Check complete carry layers as controls of the uniform invariant."""
    from .auxiliary_stationary_rays import positive_odd_base, root_cycle
    from .odd_auxiliary_growth import analyze_base

    rows = []
    for base in range(3, maximum_base+1, 2):
        if not positive_odd_base(base):
            continue
        record = analyze_base(base)
        if record['critical_second_sum_indices']:
            continue
        assert record['all_width_growth_obstruction_proved']
        walk = root_cycle(base)
        half, states, edges = base//2, 0, 0
        for i, layer in enumerate(record['image_product_relation']['layers']):
            c, d, _, _, k = walk[i % len(walk)]['state']
            r = k+d-c
            for (a, z, e, f, p), changed in layer:
                states += 1
                if changed:
                    assert p+e-f == r+half+2-2*c-(base+1)*d
                    assert (c, d) != (0, 0) or k == half-1
                    assert (c, d) != (1, 1) or k == half+1
                else:
                    assert (a, z, p+e-f) == (c, d, r)
        edges = sum(map(len, record['image_product_relation']['edges']))
        rows.append({'base': base, 'period': len(walk), 'image_layer_states': states,
                     'image_layer_edges': edges})
    return {'maximum_base': maximum_base, 'rows': rows,
            'bases': len(rows), 'image_layer_states': sum(r['image_layer_states'] for r in rows),
            'image_layer_edges': sum(r['image_layer_edges'] for r in rows)}
