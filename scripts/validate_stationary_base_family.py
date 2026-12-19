"""Independently check unbounded affine witnesses and literal buffer controls."""
from fractions import Fraction
from hashlib import sha256
from math import gcd
import gzip
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_stationary_plateau_buffers import independent_edges, check_buffer, plateau, prefix
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/even_core_checkpoint_verification.json'
CHECKPOINT_SHA = 'f0aba0f28fafe3c203de7f72b7cd9360e683ca54aa65e53a78fcb56862ec18e5'
KINDS = ('A', 'E', 'B', 'C', 'D')
B = (6, 0, 4)
M = (4, 0, 5)
ONE = (0, 0, 1)
ZERO = (0, 0, 0)


def plus(*terms):
    return tuple(sum(t[i] for t in terms) for i in range(3))


def times(value, term):
    return tuple(value*x for x in term)


def minus(left, right):
    return plus(left, times(-1, right))


def scalar(value):
    return (0, 0, value)


def expected_state(kind, x):
    flags = {'A': (0, 0, 1, 1), 'E': (0, 0, 1, 0), 'B': (0, 1, 1, 0),
             'C': (1, 0, 0, 1), 'D': (1, 1, 0, 0)}[kind]
    pending = {'A': plus(x, ONE), 'E': (3, 0, 1), 'B': minus(x, ONE),
               'C': plus(x, times(-1, B), ONE),
               'D': plus(x, times(-1, B), scalar(-1))}[kind]
    return tuple(scalar(bit) for bit in flags)+(pending,)


def expected_rows():
    x_values = [(0, 3, 1), (3, 0, 1), (3, 3, 4), (6, 3, 4), (9, 3, 7)]
    output_offsets = [minus(B, scalar(4)), None, times(3, B), minus(times(3, B), scalar(3)),
                      plus(times(5, B), ONE)]
    records = []
    for kind, x, offset in zip(KINDS, x_values, output_offsets):
        domain = [(1, 0, -1), (0, 1, 0), (1, -1, -1)] if kind == 'A' else (
            [(1, 0, 0), (0, 1, 0), (0, -1, 0)] if kind == 'E' else
            [(1, 0, 0), (0, 1, 0), (1, -1, 0)])
        records.append({'class': kind, 'x': x, 'domain_nonnegative': domain,
                        'state': expected_state(kind, x),
                        'next_x': B if kind == 'E' else minus(offset, times(2, x))})
    return records


def normalized(value):
    return json.loads(json.dumps(value))


def combination(constraints, goal, witness):
    """Check only exact sums; no producer solver or bounded sampling is used."""
    assert isinstance(witness, list)
    generators = list(constraints)+[ONE]
    result = [Fraction(0)]*3
    seen = set()
    for index, numerator, denominator in witness:
        assert type(index) is int and 0 <= index < len(generators) and index not in seen
        assert type(numerator) is int and numerator >= 0
        assert type(denominator) is int and denominator > 0
        seen.add(index)
        weight = Fraction(numerator, denominator)
        for i in range(3):
            result[i] += weight*generators[index][i]
    assert result == list(goal), (result, goal)


def check_symbolic(data):
    rows = expected_rows()
    assert data['symbolic_rows'] == normalized(rows)
    expected_keys = [(r['class'], target) for r in rows for target in
                     (('B',) if r['class'] == 'E' else KINDS)]
    assert [(r['source_class'], r['target_class']) for r in data['symbolic_cells']] == expected_keys
    source_index = {r['class']: r for r in rows}
    live, dead, combinations_checked = 0, 0, 0
    for cell in data['symbolic_cells']:
        kind, target = cell['source_class'], cell['target_class']
        row = source_index[kind]
        y = row['next_x']
        ranges = {'A': (ONE, (3, 0, -2)), 'E': ((3, 0, 1), (3, 0, 1)),
                  'B': ((3, 0, 4), B if kind == 'E' else (6, 0, 1)),
                  'C': (B, (9, 0, 4)), 'D': ((9, 0, 7), (12, 0, 7))}
        lower, upper = ranges[target]
        constraints = row['domain_nonnegative']+[minus(y, lower), minus(upper, y)]
        assert cell['constraints_nonnegative'] == normalized(constraints)
        if 'infeasible_witness' in cell:
            combination(constraints, scalar(-1), cell['infeasible_witness'])
            combinations_checked += 1
            dead += 1
            continue
        q, z = row['state'], expected_state(target, y)
        c, d, e, f, k = q
        cc, dd, ee, ff, kk = z
        s = plus(times(1+d[2], B), times(-1, k), scalar(-1), times(-1, dd))
        low_h = plus(s, c, times(-cc[2], B))
        high_h = plus(s, dd, times(-d[2], B))
        total = plus(low_h, high_h)
        low_f = plus(total, e, times(-ee[2], B))
        high_f = plus(total, ff, times(-f[2], B))
        assert cell['input_symbol'] == list(s) and cell['second_sum'] == list(total)
        identities = {'stationary_output': minus(plus(low_f, k), s),
                      'target_pending_digit': minus(high_f, kk),
                      'low_carry_equals_source_high': minus(cc, d)}
        assert cell['zero_identities'] == normalized(identities)
        assert set(cell['zero_identity_witnesses']) == set(identities)
        for name, identity in identities.items():
            witnesses = cell['zero_identity_witnesses'][name]
            assert len(witnesses) == 2
            combination(constraints, identity, witnesses[0])
            combination(constraints, times(-1, identity), witnesses[1])
            combinations_checked += 2
        goals = {}
        for name, digit in (('source_pending', k), ('zlow', low_h), ('zhigh', high_h),
                            ('flow', low_f), ('fhigh', kk)):
            goals[name+'_nonnegative'] = digit
            goals[name+'_below_base'] = plus(B, scalar(-1), times(-1, digit))
        goals['input_noncritical'] = (minus(s, B) if kind in ('B', 'D') else
                                      plus(B, scalar(-2), times(-1, s)))
        if kind == 'E':
            assert total == minus(B, ONE)
        else:
            goals['second_sum_noncritical'] = (minus(total, B) if kind in ('A', 'C') else
                                               plus(B, scalar(-2), times(-1, total)))
        assert cell['goals_nonnegative'] == normalized(goals)
        assert set(cell['nonnegative_combination_witnesses']) == set(goals)
        for name, goal in goals.items():
            combination(constraints, goal, cell['nonnegative_combination_witnesses'][name])
            combinations_checked += 1
        live += 1

    # These identities hold as affine polynomials for unbounded n and j.
    labels = {'A': (0, 1, 0), 'E': (1, 0, 0), 'B': (1, 1, 1),
              'C': (2, 1, 2), 'D': (3, 1, 3)}
    offsets = {'A': 0, 'B': 1, 'C': 1, 'D': 2}
    constant = (2, 0, -1)
    for row in rows:
        kind, y = row['class'], row['next_x']
        target_label = times(Fraction(1, 3), minus(y, ONE))
        if kind in ('B', 'D'):
            target_label = plus(target_label, ONE)
        affine_image = minus(constant, times(2, labels[kind]))
        if kind == 'E':
            affine_image = minus(constant, times(2, affine_image))
            assert target_label == affine_image
        else:
            assert minus(target_label, affine_image) == times(offsets[kind], M)
    assert minus(times(3, M), times(3, plus(M, scalar(2)))) == scalar(-6)
    assert live == 11 and dead == 10
    return {'unbounded_parameter_cells': live+dead, 'feasible_cells': live,
            'infeasible_cells': dead, 'rational_combinations_checked': combinations_checked,
            'affine_shortcut_identities_checked': True,
            'finite_parameter_cutoff_used': False}


def check_instance(graph):
    base = graph['base']
    assert type(base) is int and base >= 4 and base % 6 == 4
    n = (base-4)//6
    expected_states = []
    for row in expected_rows():
        count = n if row['class'] == 'A' else 1 if row['class'] == 'E' else n+1
        for j in range(count):
            ev = lambda v: v[0]*n+v[1]*j+v[2]
            expected_states.append({'class': row['class'], 'x': ev(row['x']),
                                    'state': [ev(v) for v in row['state']], 'next_x': ev(row['next_x'])})
    assert graph['states'] == expected_states
    assert len(expected_states) == (2*base+4)//3
    index = {(r['class'], r['x']): i for i, r in enumerate(expected_states)}
    assert graph['root'] == index['C', base]
    expected_edges = []
    by_x = {r['x']: r['class'] for r in expected_states if r['x'] != base}
    for source, row in enumerate(expected_states):
        y = row['next_x']
        target_kind = ('B' if row['class'] == 'E' else 'C') if y == base else by_x[y]
        target = index[target_kind, y]
        q, z = tuple(row['state']), tuple(expected_states[target]['state'])
        symbol = base*(1+q[1])-q[4]-1-z[1]
        assert (symbol, z) in independent_edges(base, q, symbol)
        expected_edges.append([source, target, symbol])
    assert graph['edges'] == expected_edges
    assert sorted(edge[1] for edge in expected_edges) == list(range(len(expected_states)))
    current, pattern = graph['root'], []
    while True:
        _, current, symbol = expected_edges[current]
        pattern.append(symbol)
        if current == graph['root']:
            break
        assert len(pattern) <= len(expected_states)
    assert graph['pattern'] == pattern
    assert pattern[0] == (2 if base == 4 else base-3)
    divisor = gcd((2*base+13)//3, 2*base+7)
    assert divisor == (3 if base % 18 == 16 else 1)
    modulus = (2*base+7)//divisor
    residue, order = 1, 0
    while True:
        residue = -2*residue % modulus
        order += 1
        if residue == 1:
            break
        assert order <= modulus
    assert graph['order_modulus'] == modulus and graph['multiplicative_order'] == order
    assert len(pattern) == order-1
    buffer = graph['buffer_graph']
    assert buffer['base'] == base and buffer['pattern'] == pattern
    control = check_buffer(buffer)
    return {'base': base, 'permutation_states': len(expected_states),
            'pattern_period': len(pattern), 'order_modulus': modulus, 'multiplicative_order': order,
            'phase_states': control['states'], 'phase_edges': control['edges']}


def finite_controls(instances):
    one_step, replayed, details = 0, 0, []
    for graph in instances:
        base, pattern = graph['base'], graph['pattern']
        cases, iterations = 0, 0
        for pairs in (1, len(pattern), len(pattern)+1):
            sums = [pattern[i % len(pattern)] for i in range(pairs)]
            for split in range(3):
                for center in ((), (0,), (base-1,), (0, base-1), (base-1, 0), (base-1, base-1)):
                    low, high = [], []
                    for i, symbol in enumerate(sums):
                        a = min(symbol, base-1)
                        if split == 1 or (split == 2 and i % 2):
                            a = symbol-a
                        low.append(a)
                        high.append(symbol-a)
                    digits = low+list(center)+high[::-1]
                    width = len(digits)
                    value = sum(d*base**i for i, d in enumerate(digits))
                    result = plateau(value, width, base)
                    assert result is not None and prefix(*result, base, pairs-1) == sums[:-1]
                    cases += 1
        pairs = 2*len(pattern)+1
        sums = [pattern[i % len(pattern)] for i in range(pairs)]
        width = 2*pairs
        value = sum(min(s, base-1)*base**i+max(0, s-base+1)*base**(width-1-i)
                    for i, s in enumerate(sums))
        for step in range(pairs):
            assert prefix(value, width, base, pairs-step) == sums[:pairs-step]
            result = plateau(value, width, base)
            assert result is not None
            value, width = result
            iterations += 1
        one_step += cases
        replayed += iterations
        details.append({'base': base, 'one_step_finite_center_controls': cases,
                        'initial_empty_center_width': 2*pairs, 'guaranteed_maps_replayed': iterations})
    return {'one_step_finite_center_controls': one_step, 'guaranteed_maps_replayed': replayed,
            'instances': details, 'finite_controls_are_not_the_all_base_proof': True}


def validate(certificate, controls=True):
    assert certificate['schema'] == 'stationary-base-family-v1'
    assert certificate['all_bases_congruent_to_four_modulo_six'] is True
    assert certificate['base_parameter'] == 'b=6n+4, n>=0 integer'
    assert certificate['arbitrary_finite_centers_and_digit_splits'] is True
    assert certificate['prefix_pairs_lost_per_map'] == 1
    assert certificate['exact_constructed_pattern_period_formula'] == 'ord_D(-2)-1'
    assert certificate['order_modulus_formula'] == '(2b+7)/gcd((2b+13)/3,2b+7)'
    for key in ('complete_base_classification_asserted', 'shortest_unrestricted_root_return_asserted',
                'one_fixed_finite_seed_infinite_survival_asserted', 'ordinary_lychrel_existence_asserted'):
        assert certificate[key] is False
    assert [g['base'] for g in certificate['finite_instances']] == list(range(4, 125, 6))
    return {'symbolic_verification': check_symbolic(certificate),
            'finite_instances': [check_instance(g) for g in certificate['finite_instances']],
            'finite_controls': finite_controls(certificate['finite_instances']) if controls else None}


def main():
    path = 'results/stationary_base_family_certificate.json.gz'
    certificate = json.loads(gzip.decompress((ROOT/path).read_bytes()))
    for source, expected in certificate['source_hashes'].items():
        assert sha256((ROOT/source).read_bytes()).hexdigest() == expected, source
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 1040
    result = validate(certificate)
    scope = {key: value for key, value in certificate.items()
             if key not in ('schema', 'symbolic_rows', 'symbolic_cells', 'finite_instances', 'source_hashes')}
    report = {'status': 'stationary_base_family_independently_verified',
              'certificate': path, 'certificate_sha256': sha256((ROOT/path).read_bytes()).hexdigest(),
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': preserved,
              'source_hashes': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in
                                ('scripts/validate_stationary_base_family.py',
                                 'scripts/validate_stationary_plateau_buffers.py',
                                 'scripts/validate_binary_flexible_returns.py',
                                 'scripts/validate_binary_guarded_returns.py')}, **result, **scope}
    (ROOT/'results/stationary_base_family_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k not in ('finite_instances', 'finite_controls', 'source_hashes')}))
    print(json.dumps({'finite_instances': len(result['finite_instances']),
                      'permutation_states': sum(r['permutation_states'] for r in result['finite_instances']),
                      'phase_states': sum(r['phase_states'] for r in result['finite_instances']),
                      'phase_edges': sum(r['phase_edges'] for r in result['finite_instances']),
                      'finite_center_controls': result['finite_controls']['one_step_finite_center_controls'],
                      'guaranteed_maps_replayed': result['finite_controls']['guaranteed_maps_replayed']}))


if __name__ == '__main__':
    main()
