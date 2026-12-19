#!/usr/bin/env python3
"""Independently rebuild the quantitative quaternary prefix premises."""
from fractions import Fraction
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = 'results/closure_checkpoint_verification.json'
CHECKPOINT_SHA = '8df73a60e3c6976c4323b7decfb5fc1d8bd2edd2b246530556757fe3c26c1980'
SOURCES = {
    'lychrelf/quaternary_temporal_potential.py',
    'scripts/certify_quaternary_temporal_potential.py',
    'scripts/validate_quaternary_temporal_potential.py',
    'tests/test_quaternary_temporal_potential.py',
    'docs/quaternary-temporal-potential.md',
    'lychrelf/quaternary_temporal_limits.py',
    'docs/quaternary-temporal-limits.md',
    'docs/quaternary-auxiliary-normalization.md',
    'docs/stationary-plateau-buffers.md',
    'docs/quaternary-buffer-fronts.md',
}
CLASSES = {
    'R': ((1, 0, 0, 0, 0), (1, 0, 0, 1, 1)),
    'T': ((1, 0, 0, 0, 3),),
    'B': ((0, 1, 1, 0, 0), (0, 1, 1, 1, 1)),
    'E': ((0, 0, 1, 0, 1), (0, 0, 1, 1, 2)),
    'F': ((0, 1, 1, 0, 3),),
}
LOOPS = [('R', 1, 'B'), ('R', 2, 'E'), ('R', 3, 'T'),
         ('E', 1, 'F'), ('F', 3, 'F'), ('F', 4, 'R')]


@lru_cache(None)
def direct_edges(state, symbol):
    c, d, e, f, pending = state
    cc, u = divmod(symbol+c, 4)
    result = []
    for dd in (0, 1):
        v = symbol+dd-4*d
        if not 0 <= v < 4:
            continue
        ee, a = divmod(u+v+e, 4)
        for ff in (0, 1):
            z = u+v+ff-4*f
            if 0 <= z < 4:
                result.append((a+pending, (cc, dd, ee, ff, z)))
    return tuple(result)


def preserve(record):
    count = 0
    for key, value in record.items():
        if key == 'overview_documents_sha256':
            assert set(value) == {'README.md', 'docs/experiments.md'}
            continue
        if key.endswith('sha256') and isinstance(value, dict):
            for name, expected in value.items():
                assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
                count += 1
        elif key.endswith('_sha256') and isinstance(value, str):
            assert isinstance(record.get(key[:-7]), str)
            assert sha256((ROOT/record[key[:-7]]).read_bytes()).hexdigest() == value
            count += 1
        elif isinstance(value, dict):
            count += preserve(value)
    return count


def verify_local(data):
    assert data['loop_class_transitions'] == [list(row) for row in LOOPS]
    assert len(data['local_classes']) == 5
    relations, count = {}, 0
    for row, (name, states) in zip(data['local_classes'], CLASSES.items()):
        assert row['class'] == name and row['states'] == [list(q) for q in states]
        expected = sorted((q, s, t, target) for q in states for s in range(7)
                          for t, target in direct_edges(q, s))
        assert [(tuple(q), s, t, tuple(q2)) for q, s, t, q2 in row['complete_edges']] == expected
        edges = sorted({(s, t) for _, s, t, _ in expected})
        assert row['symbol_edges'] == [list(edge) for edge in edges]
        relations[name] = edges
        actual_loops = {s for s, t in edges if s == t}
        assert actual_loops == {s for x, s, _ in LOOPS if x == name}
        for x, s, y in LOOPS:
            if x == name:
                assert {q2 for _, a, b, q2 in expected if a == b == s} == set(CLASSES[y])
        count += len(expected)
    assert count == 56
    assert not any(s == t == 4 and y == y2 for x, s, y in LOOPS for y2, t, z in LOOPS)
    return relations


def verify_symbolic(data, relations):
    """Propagate all coefficient vectors by strict path length, independently."""
    names = tuple(CLASSES)
    following = {(x, s): y for x, s, y in LOOPS}
    frontiers = {}
    for name in names:
        weights = []
        for s in range(7):
            vector = [0]*6
            if (name, s) in following:
                vector[1+names.index(following[name, s])] = 1
            weights.append(tuple(vector))
        active = {(s, weights[s]) for s in range(7)}
        all_vectors = {v for _, v in active}
        for length in range(1, 8):
            active = {(t, (v[0]+1,)+tuple(v[i]+weights[t][i] for i in range(1, 6)))
                      for s, v in active for u, t in relations[name] if u == s and t != s}
            all_vectors |= {v for _, v in active}
            if not active:
                break
        assert not active, 'strict symbol cycle'
        frontiers[name] = sorted(list(v) for v in all_vectors if not any(
            v != w and all(a <= b for a, b in zip(v, w)) for w in all_vectors))
    expected = {
        'R': [[3, 0, 1, 0, 1, 0], [3, 0, 1, 1, 0, 0]],
        'T': [[1, 0, 0, 0, 0, 0]], 'B': [[2, 0, 0, 0, 0, 0]],
        'E': [[3, 0, 0, 0, 0, 1]], 'F': [[2, 1, 0, 0, 0, 1]],
    }
    assert frontiers == expected
    assert data['symbolic_weighted_path_envelopes'] == {
        'coefficient_order': ['constant']+list(names), 'frontiers': expected}


def verify_ranks(data, relations):
    """Enumerate strict first-symbol paths with independently accumulated costs."""
    following = {(x, s): y for x, s, y in LOOPS}
    rows = data['weighted_rank_tables']
    assert len(rows) == 65
    previous = {name: 0 for name in CLASSES}
    roots = []
    for radius, row in enumerate(rows):
        assert row['radius'] == radius and set(row['classes']) == set(CLASSES)
        current = {}
        for name in CLASSES:
            weights = [previous[following[name, s]] if (name, s) in following else 0 for s in range(7)]
            offsets = [0]*7
            if radius:
                for start in range(7):
                    paths = [(start, 0, {start})]
                    for s, cost, seen in paths:
                        offsets[start] = max(offsets[start], cost)
                        for u, t in relations[name]:
                            if s == u and t != u:
                                assert t not in seen
                                paths.append((t, cost+1+weights[t], seen | {t}))
                bound = max(a+b for a, b in zip(offsets, weights))
            else:
                bound = 0
            assert row['classes'][name] == {'bound': bound, 'offsets': offsets}
            current[name] = bound
        roots.append(current['R'])
        if radius:
            assert current == {'R': 3+previous['T']+max(previous['B'], previous['E']),
                               'T': 1, 'B': 2, 'E': 3+previous['F'],
                               'F': 2+previous['R']+previous['F']}
        previous = current
    assert roots[:4] == [0, 3, 7, 9]
    for radius in range(4, len(roots)):
        assert roots[radius] == roots[radius-1]+roots[radius-3]+2
    assert data['root_bound_recurrence'] == {
        'A_0': 0, 'A_1': 3, 'A_2': 7, 'A_3': 9,
        'recurrence_start': 4, 'formula': 'A_r=A_(r-1)+A_(r-3)+2'}
    assert data['growth_bound'] == {
        'lambda_equation': 'lambda^3=lambda^2+1', 'lambda_interval': ['1.46557', '1.46558'],
        'formula': 'A_r<=9*lambda^(r-2)-2 for r>=1'}
    lower, upper = map(Fraction, data['growth_bound']['lambda_interval'])
    assert 1 < lower < upper and lower**3-lower**2-1 < 0 < upper**3-upper**2-1
    assert upper < Fraction(9, 5) and lower > Fraction(11, 9)


def verify_controls(data):
    following = {(x, s): y for x, s, y in LOOPS}
    paths = {(q, 0, 0) for q in CLASSES['R']}
    values = {name: [0] for name in CLASSES}
    total_edges = 0
    rows = data['finite_prefix_controls']
    assert len(rows) == 5
    for radius, row in enumerate(rows, 1):
        previous = values
        values = {}
        for name in CLASSES:
            offsets = data['weighted_rank_tables'][radius]['classes'][name]['offsets']
            values[name] = [offsets[s]+(value if (name, s) in following else 0)
                            for s in range(7)
                            for value in previous[following.get((name, s), name)]]
        paths = {(target, 7*source+s, 7*output+t)
                 for q, source, output in paths for s in range(7)
                 for t, target in direct_edges(q, s)}
        edges = sorted({(source, target) for _, source, target in paths})
        root = values['R']
        changes = [root[s]-root[t] for s, t in edges if s != t]
        assert min(changes) >= 1
        for s, t in edges:
            if s == t:
                last = -1
                for _ in range(radius):
                    s, digit = divmod(s, 7)
                    assert digit != 4 or last != 4
                    last = digit
        assert row == {
            'radius': radius, 'edges': len(edges), 'terminal_paths': len(paths),
            'minimum_strict_decrease': min(changes), 'maximum_potential': max(root),
            'edges_digest': sha256(json.dumps(edges, separators=(',', ':')).encode()).hexdigest(),
            'potentials_digest': sha256(json.dumps(root, separators=(',', ':')).encode()).hexdigest()}
        total_edges += len(edges)
    return total_edges


def verify_delays(rows):
    assert len(rows) == 8
    for k, row in enumerate(rows, 1):
        source = list(map(int, ('001'*k+'2'+'312'*k)[::-1]))
        changes, time, previous = [], 0, 2
        while True:
            middle, carry = [], 1
            for a, b in zip(source, source[::-1]):
                carry, digit = divmod(a+b+carry, 4)
                middle.append(digit)
            if carry:
                break
            target, carry = [], 0
            for a, b in zip(middle, middle[::-1]):
                carry, digit = divmod(a+b+carry, 4)
                target.append(digit)
            target.append(carry)
            time += 1
            outer = target[0]+target[-1]
            if outer != previous:
                changes.append([time, previous, outer])
                previous = outer
            source = target
            assert time <= 9*k+60, 'control exceeds conservative termination guard'
        assert row == {'k': k, 'initial_width': 6*k+1, 'successful_maps': time,
                       'outer_symbol_changes': changes}
        assert 3*k <= changes[0][0] <= time


def verify_claims(data):
    for key in ('all_radius_strict_prefix_potential', 'uniform_bound_on_prefix_changes',
                'quantitative_moving_head_observation_bound', 'finite_orbit_segments_covered'):
        assert data[key] is True
    for key in ('uniform_stabilization_time_asserted', 'all_unbounded_head_embeddings_excluded',
                'infinite_finite_P_seed_existence_asserted',
                'ordinary_lychrel_existence_or_nonexistence_asserted',
                'finite_controls_used_as_unbounded_proof'):
        assert data[key] is False
    assert data['observation_bound'] == {
        'forbidden_pair': [4, 4], 'minimum_four_block_length': 2,
        'source_map_must_be_defined': True,
        'formula': 'N(L)<=A_(L+2)+max(0,2*L+4-m0)',
        'short_width_allowance': 'max(0,2*L+4-m0)',
        'terminal_state_additional_allowance': 1,
        'monotone_head_lengths_required': False, 'selected_times_required_distinct': True}


def validate(data, hashes=True):
    assert data['schema'] == 'quaternary-temporal-potential-v1' and data['base'] == 4 and data['map'] == 'P'
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == data['preserved_non_overview_bindings'] == 1277
    assert set(data['source_hashes']) == SOURCES
    if hashes:
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    verify_claims(data)
    relations = verify_local(data)
    verify_symbolic(data, relations)
    verify_ranks(data, relations)
    total_edges = verify_controls(data)
    verify_delays(data['delayed_change_controls'])
    return {'status': 'quaternary_temporal_potential_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 1277, 'imports_producer_arithmetic': False,
            'complete_local_edges': 56, 'symbolic_envelopes': 5, 'rank_table_rows': 65,
            'finite_prefix_relations': 5, 'finite_prefix_edges': total_edges,
            'literal_delayed_change_orbits': 8,
            'all_radius_potential_induction_is_written_proof': True,
            'quantitative_moving_head_observation_bound': True,
            'short_width_and_final_state_allowances_verified': True,
            'uniform_stabilization_time_asserted': False,
            'all_unbounded_head_embeddings_excluded': False,
            'ordinary_lychrel_existence_or_nonexistence_asserted': False}


def main():
    name = 'results/quaternary_temporal_potential_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    result = validate(data)
    result.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/quaternary_temporal_potential_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
