"""Independently rebuild Q column relations, root orbits, blocks, and controls.

No producer arithmetic, transition function, SCC helper, or signed-power
helper is imported. All-parameter proof text is bound separately; bounded
graph reconstruction is not represented as an unbounded mathematical proof.
"""
from collections import deque
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/center_padding_checkpoint_verification.json'
CHECKPOINT_SHA = 'd16b0745cce38d2dfbd1b7d871aa47380bc08061bb2de1f874d6f41889623e62'
BOUND_FILES = {
    CHECKPOINT, 'docs/auxiliary-stationary-rays.md',
    'lychrelf/auxiliary_stationary_rays.py',
    'scripts/certify_auxiliary_stationary_rays.py',
    'scripts/validate_auxiliary_stationary_rays.py',
    'tests/test_auxiliary_stationary_rays.py',
    'lychrelf/stationary_plateau_buffers.py',
    'lychrelf/stationary_arithmetic_classification.py',
    'lychrelf/binary_overflow_schedule.py',
    'docs/stationary-arithmetic-classification.md',
    'docs/nineteen-center-padding.md',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
}
ROOTS = {(0, 0, 1, 0, 0), (0, 0, 1, 1, 1)}


def exact_edges(base, state, symbol=None):
    """Enumerate all inward carry bits directly from the four digit equations."""
    c, d, e, f, k = state
    result = set()
    for cc, dd, ee, ff in product((0, 1), repeat=4):
        s = base*(cc+d+ee)-c-dd-e-k if symbol is None else symbol
        u, v = s+c-base*cc, s+dd-base*d
        a, kk = u+v+e-base*ee, u+v+ff-base*f
        if 0 <= s <= 2*base-2 and all(0 <= digit < base for digit in (u, v, a, kk)):
            if symbol is None:
                assert a+k == s
            result.add((a+k, (cc, dd, ee, ff, kk)))
    return result


def reachable(starts, successor):
    found, queue, relation = set(starts), deque(starts), {}
    while queue:
        source = queue.popleft()
        relation[source] = successor(source)
        for _, target in relation[source]:
            if target not in found:
                found.add(target)
                queue.append(target)
    return found, relation


def verify_partition(record):
    """Certify SCCs by two reachability checks and strict condensation ranks."""
    count = len(record['states'])
    parts, ranks = record['components'], record['component_ranks']
    assert sorted(v for part in parts for v in part) == list(range(count))
    assert len(ranks) == len(parts) and all(type(rank) is int and rank >= 0 for rank in ranks)
    membership = {v: i for i, part in enumerate(parts) for v in part}
    forward = {v: set() for v in range(count)}
    backward = {v: set() for v in range(count)}
    predecessors = {i: set() for i in range(len(parts))}
    cyclic = set()
    for a, z, _ in record['edges']:
        if membership[a] == membership[z]:
            forward[a].add(z)
            backward[z].add(a)
            cyclic.update((a, z))
        else:
            assert ranks[membership[a]] < ranks[membership[z]]
            predecessors[membership[z]].add(membership[a])
    for i, part in enumerate(parts):
        assert part
        for adjacency in (forward, backward):
            found, stack = {part[0]}, [part[0]]
            while stack:
                for target in adjacency[stack.pop()]:
                    if target not in found:
                        found.add(target)
                        stack.append(target)
            assert found == set(part)
        assert ranks[i] == max((ranks[j]+1 for j in predecessors[i]), default=0)
    assert record['cyclic_vertices'] == sorted(cyclic)
    return bool(cyclic)


def reconstruct_graph(record):
    base = record['base']
    found, relation = reachable(ROOTS, lambda q: exact_edges(base, q))
    states = [tuple(q) for q in record['states']]
    assert len(states) == len(set(states)) and set(states) == found
    assert {states[i] for i in record['starts']} == ROOTS
    assert len(record['starts']) == 2 and record['complete'] is True
    recorded = {state: set() for state in states}
    assert len(record['edges']) == len({tuple(row) for row in record['edges']})
    for a, z, symbol in record['edges']:
        assert 0 <= a < len(states) and 0 <= z < len(states)
        recorded[states[a]].add((symbol, states[z]))
    assert recorded == relation
    return len(states), len(record['edges']), verify_partition(record)


def signed_group(modulus):
    group, value = set(), 1
    while value not in group:
        group.add(value)
        value = 2*value % modulus
    return group | {-value % modulus for value in group}


def verify_decision(row):
    base, modulus, orbit = row['base'], row['modulus'], row['orbit']
    assert type(base) is int and base >= 3 and base % 2 == 1
    assert modulus == 2*base+7 and row['root_coordinate'] == base+6
    assert orbit and orbit[0] == base+6 and len(set(orbit)) == len(orbit)
    assert all(0 <= value < modulus for value in orbit)
    assert all(y == -2*x % modulus for x, y in zip(orbit, orbit[1:]+orbit[:1]))
    traps = {(modulus-1)//4, (3*modulus+1)//4}
    indices = [i for i, value in enumerate(orbit) if value in traps]
    assert row['trap_indices'] == indices
    assert row['positive'] == (not indices) == (5 not in signed_group(modulus))


def verify_cycle(record, decision):
    base, rows = record['base'], record['root_cycle']
    assert record['modulus'] == 2*base+7 and decision['positive'] is True
    assert [row['coordinate'] for row in rows] == decision['orbit']
    flags = {'A': (0, 0, 1, 1), 'B': (0, 1, 1, 0),
             'C': (1, 0, 0, 1), 'D': (1, 1, 0, 0)}
    assert tuple(rows[0]['state']) == (0, 0, 1, 1, 1)
    assert tuple(rows[-1]['state']) == (1, 0, 0, 1, base//2)
    for row, following in zip(rows, rows[1:]+rows[:1]):
        q, z, s = tuple(row['state']), tuple(row['target_state']), row['input_symbol']
        assert (s, z) in exact_edges(base, q)
        assert z == tuple(following['state'])
        assert row['target_class'] == following['class']
        assert row['target_coordinate'] == following['coordinate']
        assert q[:4] == flags[row['class']]
        c, d, _, f, k = q
        assert row['coordinate'] == (k+(base+3)*c+d-f-base-1) % (2*base+7)
        assert row['second_sum'] == (s+c-base*z[0])+(s+z[1]-base*d)
        assert s != base-1
    assert record['pattern'] == [row['input_symbol'] for row in rows]


def digits(value, width, base):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return result


def rev(value, width, base):
    result = 0
    for digit in digits(value, width, base):
        result = base*result+digit
    return result


def verify_padding(base, pattern, record):
    length, power = len(pattern), base**len(pattern)
    u, v = 0, 0
    for symbol in pattern:
        v = base*v+symbol
    for symbol in reversed(pattern):
        u = base*u+symbol
    assert length > 0 and 0 <= u < power and 0 <= v < power
    carry, d = divmod(u+rev(v, length, base)+1, power)
    j, remainder = divmod(v+rev(u, length, base), base)
    assert carry == 1 and remainder == 0 and 0 <= j < power
    assert [a+b for a, b in zip(digits(d, length, base), reversed(digits(j, length, base)))] == pattern
    assert pattern[-1] == v % base == base//2 and d < base**(length-1)
    assert record == {
        'block_pairs': length, 'block_power': power, 'U': u, 'V': v, 'D': d, 'J': j,
        'low_second_carry': 1, 'high_second_remainder': 0, 'last_pair_sum': base//2,
        'V_low_digit': base//2, 'D_high_digit': 0, 'all_centers_and_splits': True,
        'inner_overflow_adds_one_to_last_pair': True,
        'inner_domain_equivalence_asserted': False}


def reconstruct_buffer(record):
    base, pattern = record['base'], record['pattern']
    assert pattern and 0 <= pattern[0] <= base-2
    starts = {(0, q) for q in ROOTS}
    def successor(key):
        phase, q = key
        return {(output, ((phase+1) % len(pattern), z))
                for output, z in exact_edges(base, q, pattern[phase])}
    found, relation = reachable(starts, successor)
    states = [(phase, tuple(q)) for phase, q in record['states']]
    assert len(states) == len(set(states)) and set(states) == found
    assert len(record['starts']) == 2 and {states[i] for i in record['starts']} == starts
    recorded = {q: set() for q in states}
    assert len(record['edges']) == len({tuple(edge) for edge in record['edges']})
    for a, z, output in record['edges']:
        assert 0 <= a < len(states) and 0 <= z < len(states)
        recorded[states[a]].add((output, states[z]))
    assert recorded == relation
    bad = [i for i, (a, _, output) in enumerate(record['edges'])
           if output != pattern[states[a][0]]]
    assert record['incorrect_output_edges'] == bad
    assert all(not relation[states[record['edges'][i][1]]] for i in bad)
    assert record['complete'] is True
    assert record['incorrect_outputs_have_no_next_input_edge'] is True
    assert record['prefix_pairs_lost_per_map'] == 1
    return len(states), len(record['edges'])


def literal_q(word, base):
    width = len(word)
    value = sum(digit*base**i for i, digit in enumerate(word))
    first = value+rev(value, width, base)
    if first >= base**width:
        return None
    return digits(first+rev(first, width, base)+1, width+1, base)


def literal_word(pattern, center, width, base, mirrored):
    lows = [min(symbol, base-1) for symbol in pattern]
    highs = [max(symbol-base+1, 0) for symbol in pattern]
    if mirrored:
        lows, highs = highs, lows
    return lows+digits(center, width, base)+list(reversed(highs))


def replay_controls(record, cases):
    bases = [5, 9, 13, 19, 29, 49]
    by_base = {case['base']: case['pattern'] for case in cases}
    count, branches, inputs, maps = 0, [0, 0], 0, 0
    for base in bases:
        pattern = by_base[base]
        length = len(pattern)
        for width in range(4):
            power = base**width
            for center in sorted({0, power//2, power-1}):
                e, h = divmod(center+rev(center, width, base), power)
                expected = h+rev(h, width, base)+1+e*power
                for mirrored in (False, True):
                    word = literal_word(pattern, center, width, base, mirrored)
                    output = literal_q(word, base)
                    assert output is not None and len(output) == width+2*length+1
                    assert [output[i]+output[-1-i] for i in range(length)] == pattern[:-1]+[pattern[-1]+e]
                    assert output[length:-length] == digits(expected, width+1, base)
                    count += 1
                    branches[e] += 1
            for pairs in (1, length, length+1):
                prefix = [pattern[i % length] for i in range(pairs)]
                word = literal_word(prefix, power-1, width, base, True)
                for elapsed in range(pairs):
                    assert [word[i]+word[-1-i] for i in range(pairs-elapsed)] == prefix[:pairs-elapsed]
                    word = literal_q(word, base)
                    assert word is not None
                    maps += 1
                inputs += 1
    expected_record = {'bases': bases, 'center_widths': [0, 1, 2, 3],
        'padding_controls': count, 'branch_counts': branches,
        'guaranteed_duration_inputs': inputs, 'guaranteed_maps_replayed': maps,
        'finite_controls_used_as_unbounded_proof': False}
    assert record == expected_record
    return expected_record


def symbolic_checks(progressions):
    # Exact affine coefficients of m and one, with b=2m+1; no sampled m.
    def linear(*terms):
        return tuple(sum(scale*pair[i] for scale, pair in terms) for i in (0, 1))
    n, root, g, trap_e = (4, 9), (2, 7), (1, 2), (3, 7)
    assert linear((2, root), (-1, n)) == (0, 5)
    assert linear((4, root), (-2, n)) == (0, 10)
    assert linear((4, g), (-1, n)) == (0, -1)
    assert linear((1, g), (1, trap_e), (-1, n)) == (0, 0)
    assert linear((-2, g), (1, n)) == (2, 5)  # b+4, first missing residue
    assert linear((-2, trap_e), (2, n)) == (2, 4)  # b+3
    assert linear((4, g), (-1, n)) == (0, -1)  # F^2(g)=-1
    assert linear((4, trap_e), (-3, n)) == (0, 1)  # F^2(-g)=1
    assert linear((-2, root), (1, n)) == (0, -5)
    expected = [{'residue': 9, 'modulus': 10, 'obstruction_divisor': 5},
                {'residue': 5, 'modulus': 34, 'obstruction_divisor': 17},
                {'residue': 43, 'modulus': 62, 'obstruction_divisor': 31}]
    assert progressions == expected
    for row in progressions:
        r, step, divisor = row['residue'], row['modulus'], row['obstruction_divisor']
        assert r >= 3 and r % 2 == 1 and step % 2 == 0
        assert (2*r+7) % divisor == 0 and 2*step % divisor == 0
        assert 5 % divisor not in signed_group(divisor)
    return {'unbounded_affine_identities_checked': 9,
            'sufficient_progressions_checked': len(progressions),
            'all_parameter_live_state_lemma_bound_to_frozen_document': True,
            'edge_sufficiency_padding_and_buffer_proofs_bound_to_new_document': True,
            'finite_base_cutoff_used_as_proof': False}


def validate(data, controls=True, hashes=True):
    assert data['schema'] == 'auxiliary-stationary-rays-v1'
    for key in ('all_odd_bases_classified', 'all_finite_centers_two_branch_padding_identity',
                'arbitrary_center_one_pair_loss'):
        assert data[key] is True
    for key in ('source_domain_equivalence_asserted', 'ordinary_lychrel_existence_asserted',
                'one_fixed_finite_seed_infinite_survival_asserted', 'finite_census_used_as_all_base_proof'):
        assert data[key] is False
    assert data['criterion_modulus'] == '2b+7'
    assert data['criterion_excluded_signed_residue'] == 5
    assert data['ordinary_coordinate_multiplier'] == -2
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1127
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    census, bases = data['finite_census'], list(range(3, 202, 2))
    assert census['minimum_base'] == 3 and census['maximum_base'] == 201
    assert census['finite_base_census_is_not_the_unbounded_proof'] is True
    assert [row['base'] for row in data['modular_decisions']] == bases
    assert [row['base'] for row in census['fixed_graphs']] == bases
    decisions = {row['base']: row for row in data['modular_decisions']}
    states = edges = phase_states = phase_edges = 0
    for row, graph in zip(data['modular_decisions'], census['fixed_graphs']):
        verify_decision(row)
        s, e, positive = reconstruct_graph(graph)
        states += s
        edges += e
        assert positive == row['positive']
    positives = [base for base in bases if decisions[base]['positive']]
    assert census['positive_bases'] == positives
    assert [case['base'] for case in census['positive_cases']] == positives
    for case in census['positive_cases']:
        verify_cycle(case, decisions[case['base']])
        verify_padding(case['base'], case['pattern'], case['padding'])
        assert case['buffer_graph']['pattern'] == case['pattern']
        assert case['buffer_graph']['base'] == case['base']
        s, e = reconstruct_buffer(case['buffer_graph'])
        phase_states += s
        phase_edges += e
    report = {
        'status': 'auxiliary_stationary_rays_independently_verified' if controls else
                  'auxiliary_stationary_rays_structural_checks_passed',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': 1127, 'imports_producer_arithmetic': False,
        'symbolic_coordinate_checks': symbolic_checks(data['sufficient_progressions']),
        'complete_graphs': len(bases), 'fixed_states': states, 'fixed_edges': edges,
        'positive_bases': len(positives), 'exact_root_paddings': len(positives),
        'complete_phase_graphs': len(positives), 'phase_states': phase_states, 'phase_edges': phase_edges,
        'all_odd_bases_classified': True, 'all_finite_centers_two_branch_padding_identity': True,
        'arbitrary_center_one_pair_loss': True, 'source_domain_equivalence_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'one_fixed_finite_seed_infinite_survival_asserted': False,
        'finite_census_used_as_all_base_proof': False,
    }
    if controls:
        report['literal_controls'] = replay_controls(data['literal_controls'], census['positive_cases'])
    return report


def main():
    name = 'results/auxiliary_stationary_rays_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    result = validate(data)
    result.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/auxiliary_stationary_rays_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
