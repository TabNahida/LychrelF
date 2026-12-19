"""Exact one-step predecessor languages for every stationary odd-base Q ray.

The theorem is base-unbounded. Finite language reconstructions are controls;
they do not assert a bound on temporal entry delay or ordinary Lychrel numbers.
"""
from functools import lru_cache
from itertools import product

from .auxiliary_stationary_rays import positive_odd_base, root_cycle
from .critical_odd_growth import LanguageDAG
from .odd_noncritical_growth import (
    add, mul, sub, scalar, integer_witness, legal_digit,
)


def reference_bounds(c, d, k, m):
    """Root-cycle ranges after excluding loops and their first successors."""
    lower = scalar(0) if (c, d) == (0, 0) else scalar(2) if (c, d) == (1, 0) else m
    upper = m if not d else add(mul(m, 2), scalar(-2 if c == 0 else 0))
    return [sub(k, lower), sub(upper, k)]


def reference(parity, c, d, dd):
    m, k = (2, 0, parity), (0, 1, 0)
    b = add(mul(m, 2), scalar(1))
    s = add(mul(b, 1+d), mul(k, -1), scalar(-1-dd))
    kk = add(mul(b, 1+d), mul(k, -2), scalar(-1+c-2*dd))
    r, rr = add(k, scalar(d-c)), add(kk, scalar(dd-d))
    constraints = [add(m, scalar(-2))]
    constraints += reference_bounds(c, d, k, m)+reference_bounds(d, dd, kk, m)
    assert add(r, rr) == s
    return m, b, s, r, rr, constraints


def necessary_cases():
    for parity, c, d, dd, e, f, C, D, E, F in product((0, 1), repeat=10):
        m, b, s, r, rr, common = reference(parity, c, d, dd)
        p = add(r, scalar(-e+f))
        twice = add(s, mul(p, -1), scalar(-c-D-e), mul(b, C+d+E))
        assert twice[0] % 2 == twice[1] % 2 == 0
        if twice[2] % 2:
            continue
        x = tuple(a//2 for a in twice)
        u, v = add(x, scalar(c), mul(b, -C)), add(x, scalar(D), mul(b, -d))
        low, pending = add(u, v, scalar(e), mul(b, -E)), add(u, v, scalar(F), mul(b, -f))
        constraints = common+legal_digit(p, b)+[x, sub(add(mul(b, 2), scalar(-2)), x)]
        for digit in (u, v, low, pending):
            constraints += legal_digit(digit, b)
        assert add(low, p) == s
        expected_input = add(s, mul(m, f+d-1))
        errors = [sub(x, expected_input), sub(add(pending, scalar(E-F)), rr)]
        yield {'id': [parity,c,d,dd,e,f,C,D,E,F], 'constraints': constraints,
               'flags': (C,D,E) == (d,dd,f), 'errors': errors}


def sufficient_cases():
    for parity, c, d, dd, e, f, F in product((0, 1), repeat=7):
        m, b, s, r, rr, common = reference(parity, c, d, dd)
        x = add(s, mul(m, f+d-1))
        p, pending, low = add(r, scalar(-e+f)), add(rr, scalar(-f+F)), add(rr, scalar(e-f))
        u, v = add(x, scalar(c), mul(b, -d)), add(x, scalar(dd), mul(b, -d))
        assert add(u,v,scalar(e),mul(b,-f)) == low
        assert add(u,v,scalar(F),mul(b,-f)) == pending
        assert add(low,p) == s
        constraints = common+legal_digit(p,b)+legal_digit(pending,b)+legal_digit(low,b)
        legality = [x, sub(add(mul(b,2),scalar(-2)),x)]+legal_digit(u,b)+legal_digit(v,b)
        yield {'id': [parity,c,d,dd,e,f,F], 'constraints': constraints, 'legality': legality}


def symbolic_certificate():
    necessary, sufficient = [], []
    violations = 0
    for row in necessary_cases():
        tests = [[]] if not row['flags'] else []
        tests += [[add(mul(error, sign), scalar(-1))] for error in row['errors'] for sign in (-1,1)]
        for extra in tests:
            assert integer_witness(row['constraints']+extra) is None, row['id']
        violations += len(tests)
        necessary.append({'id': row['id'], 'witness': integer_witness(row['constraints'])})
    for row in sufficient_cases():
        for bound in row['legality']:
            assert integer_witness(row['constraints']+[add(mul(bound,-1),scalar(-1))]) is None, row['id']
        violations += len(row['legality'])
        sufficient.append({'id': row['id'], 'witness': integer_witness(row['constraints'])})
    return {'necessary_cases': necessary, 'sufficient_cases': sufficient,
            'excluded_violation_systems': violations,
            'parameter_scope': 'all integers m>=2; b=2m+1',
            'finite_parameter_sampling_used_as_proof': False}


def predecessor_language(base):
    if type(base) is not int or base < 3 or base % 2 == 0 or not positive_odd_base(base):
        raise ValueError('an odd base with a stationary Q root cycle is required')
    walk = root_cycle(base)
    pattern = tuple(row['input_symbol'] for row in walk)
    critical = {i: row['state'][0] for i,row in enumerate(walk) if row['second_sum'] == base-1}
    length, m = len(pattern), base//2
    assert all(1 <= i <= length-3 for i in critical)
    assert all(abs(i-j) >= 3 for i in critical for j in critical if i != j)
    dag = LanguageDAG(base)
    @lru_cache(None)
    def build(i, history):
        if i == length:
            return 1
        choices = []
        for bit in (0,1):
            if i-1 in critical:
                left, middle = history
                if critical[i-1] == 0 and middle and not (left and bit):
                    continue
                if critical[i-1] == 1 and not middle and (left or bit):
                    continue
            symbol = pattern[i]+m*(bit+walk[i]['state'][1]-1)
            choices.append((symbol, build(i+1,(history+(bit,))[-2:])))
        return dag.node(choices)
    root = build(0,())
    assert root == dag.preimage(dag.singleton(pattern))
    assert dag.finite_preimage(dag.singleton(pattern),2*length-1) == 0
    count = 5**len(critical)*2**(length-3*len(critical))
    assert dag.count(root) == count
    nodes, mapping = dag.export([root])
    return {'base': base, 'pattern': pattern, 'reference_states': [row['state'] for row in walk],
            'critical_sites': [[i,kind] for i,kind in sorted(critical.items())],
            'nodes': nodes, 'root': mapping[root], 'predecessor_word_count': count,
            'pair_count': length, 'all_final_states_are_merging_boundaries': True,
            'width_2L_minus_1_direct_S_preimage_empty': True,
            'prefix_paths_asserted_to_have_finite_center_closure': False}


def build_certificate():
    bases = [b for b in range(5,202,2) if positive_odd_base(b)]+[767]
    return {'schema': 'odd-stationary-preimages-v1', 'symbolic': symbolic_certificate(),
            'finite_controls': [predecessor_language(b) for b in bases],
            'one_step_language_theorem_all_positive_odd_bases': True,
            'one_step_count_formula': '5^q * 2^(L-3q)',
            'all_base_center_transport_two_branches': True,
            'all_critical_temporal_entry_delays_bounded_asserted': False,
            'all_critical_growth_cycles_excluded_asserted': False,
            'all_Q_orbits_terminate_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
