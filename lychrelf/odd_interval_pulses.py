"""Dyadic interval pulses for second predecessors in every positive odd base."""
from itertools import product
from .auxiliary_stationary_rays import positive_odd_base, root_cycle
from .critical_odd_growth import LanguageDAG
from .odd_live_preimage_strips import aligned_second_predecessor_graph
from .odd_rigid_depth_pulses import projected_intermediate_root
from .odd_noncritical_growth import integer_witness


def valuation_two(value):
    if type(value) is not int or value <= 0:
        raise ValueError('a positive integer is required')
    return (value & -value).bit_length()-1


def interval_patterns(base):
    if type(base) is not int or base <= 5 or base % 2 == 0 or not positive_odd_base(base):
        raise ValueError('a stationary-positive odd base above five is required')
    walk = root_cycle(base)
    length, m, nu = len(walk), base//2, valuation_two(base+5)
    sites = [(i, 2*row['state'][0]-1) for i, row in enumerate(walk)
             if row['second_sum'] == base-1]
    if sites:
        assert (base+5)//2**nu >= 5
    patterns = []
    for choices in product(range(nu+1), repeat=len(sites)):
        heights = [0]*(length+1)
        for (phase, sign), size in zip(sites, choices):
            assert phase-nu >= 0
            for i in range(phase-size+1, phase+1):
                assert heights[i] == 0
                heights[i] = sign*(-1)**(phase-i)
        word = [row['input_symbol']+m*(heights[i]+heights[i+1])
                for i, row in enumerate(walk)]
        refs = [row['state'] for row in walk]+[walk[-1]['target_state']]
        rhos = [state[4]+state[1]-state[0]+m*h for state, h in zip(refs, heights)]
        high = [None]*(length+1)
        for j, rho in enumerate(rhos):
            if rho not in (0, 2*m):
                continue
            desired = int(rho == 0)
            for k in range(max(0, j-2), j+1):
                assert high[k] in (None, desired)
                high[k] = desired
        high = [0 if value is None else value for value in high]
        carry = (0, 0, 1, high[0], high[0])
        carries, inputs = [carry], []
        for i, rho in enumerate(rhos[1:]):
            a, d, e, f, p = carry
            A, D, E, F = d, (rho-a) % 2, f, high[i+1]
            numerator = rho-a-D+base*(A+d+f)-E
            assert numerator % 2 == 0
            x = numerator//2
            u, v = x+a-base*A, x+D-base*d
            low, pending = u+v+e-base*E, u+v+F-base*f
            assert 0 <= x <= 2*base-2 and all(0 <= z < base for z in (u, v, low, pending))
            assert low+p == word[i]
            carry = (A, D, E, F, pending)
            carries.append(carry)
            inputs.append(x)
        patterns.append({'interval_lengths': choices, 'heights': heights,
                         'intermediate_word': word, 'predecessor_word': inputs,
                         'predecessor_carries': carries})
    return {'base': base, 'pair_count': length, 'valuation_b_plus_5': nu,
            'odd_part_b_plus_5': (base+5)//2**nu,
            'critical_sites': sites, 'patterns': patterns,
            'projected_word_count': (nu+1)**len(sites)}


def control(base):
    data = interval_patterns(base)
    graph, dag = aligned_second_predecessor_graph(base), LanguageDAG(base)
    actual = projected_intermediate_root(base, graph, dag)
    expected = 0
    for row in data['patterns']:
        expected = dag.union(expected, dag.singleton(row['intermediate_word']))
    assert actual == expected and dag.count(actual) == data['projected_word_count']
    nodes, mapping = dag.export([actual])
    data['projected_nodes'], data['projected_root'] = nodes, mapping[actual]
    for name in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
        getattr(LanguageDAG, name).cache_clear()
    return data


def add(*rows): return tuple(map(sum, zip(*rows)))
def mul(n, row): return tuple(n*x for x in row)
def const(n): return (0, 0, n)
def sub(a, b): return add(a, mul(-1, b))
def equal(a, b): return [sub(a, b), sub(b, a)]
def digit(value, m): return [value, sub(mul(2, m), value)]


def symbolic_certificate():
    """Exact affine obligations over unbounded integers m and k."""
    modes, constructors, violations = [], [], 0
    m, k = (1, 0, 0), (0, 1, 0)
    b = add(mul(2, m), const(1))
    def interval(c, d, value):
        low = const(0) if (c, d) == (0, 0) else const(2) if (c, d) == (1, 0) else m
        high = m if not d else add(mul(2, m), const(-2 if not c else 0))
        return [sub(value, low), sub(high, value)]
    for mode, c, d, dd, bit in product(('U', 'N', 'P', 'T'), (0, 1), (0, 1), (0, 1), (0, 1)):
        if mode == 'N' and c == d or mode in ('P', 'T') and c != d:
            continue
        h = 0 if mode == 'U' else 1-2*c if mode == 'T' else 2*c-1
        hh = bit+d-1-h
        if hh not in (-1, 0, 1):
            continue
        kp = add(mul(1+d, b), mul(-2, k), const(-1+c-2*dd))
        r, rr = add(k, const(d-c)), add(kp, const(dd-d))
        rows = [sub(m, const(4))]+interval(c, d, k)+interval(d, dd, kp)
        if mode == 'P': rows += equal(r, m)
        if mode == 'T': rows += equal(r, mul(2*c, m))
        rows += digit(add(r, mul(h, m)), m)+digit(add(rr, mul(hh, m)), m)
        kind = 'U' if hh == 0 else 'N' if d != dd else 'T' if mode == 'P' else 'P'
        extras = []
        if kind == 'P':
            extras += [[add(mul(sign, sub(rr, m)), const(-1))] for sign in (-1, 1)]
        if mode == 'P':
            if dd != c: extras.append([])
            extras += [[add(mul(sign, sub(rr, mul(2*c, m))), const(-1))] for sign in (-1, 1)]
        if mode == 'T' and kind != 'N': extras.append([])
        for extra in extras: assert integer_witness(rows+extra) is None
        modes.append({'id': [mode, c, d, dd, bit], 'target_mode': kind,
                      'witness': integer_witness(rows), 'excluded_systems': len(extras)})
        violations += len(extras)
    for region in ('interior', 'zero', 'maximum'):
        for parity, a, d, e, f, F in product((0, 1), repeat=6):
            if region != 'interior' and (parity or (e, f, F) != ((1, 1, 1) if region == 'zero' else (0, 0, 0))):
                continue
            rho = add(mul(2, k), const(parity)) if region == 'interior' else const(0) if region == 'zero' else mul(2, m)
            D = (parity-a) % 2
            numerator = add(rho, const(-a-D), mul(2*d+f, b), const(-f))
            assert all(coef % 2 == 0 for coef in numerator)
            x = tuple(coef//2 for coef in numerator)
            u, v = add(x, const(a), mul(-d, b)), add(x, const(D), mul(-d, b))
            low, pending = add(rho, const(e-f)), add(rho, const(-f+F))
            rows = [sub(m, const(4))]
            if region == 'interior': rows += [sub(rho, const(1)), sub(add(mul(2, m), const(-1)), rho)]
            obligations = [x, sub(mul(4, m), x)]
            for value in (u, v, low, pending): obligations += digit(value, m)
            for item in obligations: assert integer_witness(rows+[add(mul(-1, item), const(-1))]) is None
            constructors.append({'id': [region, parity, a, d, e, f, F],
                                 'witness': integer_witness(rows), 'excluded_systems': len(obligations)})
            violations += len(obligations)
    return {'parameter_scope': 'all integers m>=4 and unrestricted integer k',
            'mode_cases': modes, 'construction_cases': constructors,
            'excluded_unbounded_systems': violations,
            'finite_sampling_used_as_proof': False}
