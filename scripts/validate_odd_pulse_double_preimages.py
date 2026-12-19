"""Independently check uniform odd modes and exact raw-column product graphs."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
from math import gcd
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base, root_cycle
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_noncritical_growth import plus, times, const, minus, eq, digit, feasible, value
from scripts.validate_odd_stationary_preimages import raw_reference
from scripts.validate_odd_repeated_preimage_strips import raw_edges

CHECKPOINT = 'results/twisted_checkpoint_verification.json'
CHECKPOINT_SHA = '83b132e6af0fcdf259f4bfb4500fb5f7ab0198a1486ae650afd2a4094440fdb3'
CERTIFICATE = 'results/odd_pulse_double_preimages_certificate.json.gz'
BOUND_FILES = {CHECKPOINT, 'docs/odd-pulse-double-preimages.md',
    'lychrelf/odd_pulse_double_preimages.py',
    'scripts/certify_odd_pulse_double_preimages.py',
    'scripts/validate_odd_pulse_double_preimages.py',
    'tests/test_odd_pulse_double_preimages.py',
    'lychrelf/auxiliary_stationary_rays.py',
    'lychrelf/odd_noncritical_growth.py', 'lychrelf/odd_repeated_preimage_strips.py',
    'lychrelf/odd_rigid_depth_symbolic.py', 'lychrelf/odd_rigid_depth_pulses.py',
    'lychrelf/odd_depth_transfer_invariants.py', 'lychrelf/odd_live_preimage_strips.py',
    'scripts/validate_odd_noncritical_growth.py',
    'scripts/validate_odd_stationary_preimages.py',
    'scripts/validate_odd_repeated_preimage_strips.py',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
    'docs/odd-rigid-depth-pulses.md', 'docs/odd-stationary-preimages.md',
    'docs/odd-live-preimage-strips.md', 'docs/odd-depth-transfer-invariants.md'}

ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


def heights(c, d):
    if c == d:
        return (-1, 1)
    return (1, 3) if c else (-3, -1)


def verify_symbolic(data):
    cursor, counts = 0, Counter()

    def check(key, classification, rows, following=None):
        nonlocal cursor
        saved = data['cases'][cursor]
        cursor += 1
        assert saved['id'] == list(key)
        assert saved['classification'] == classification
        if following is not None:
            assert saved['following_height'] == following
        witness = feasible(rows)
        assert (saved['integer_witness'] is None) == (witness is None)
        if witness is not None:
            assert all(value(row, *saved['integer_witness']) >= 0 for row in rows)
        if classification == 'excluded':
            assert witness is None
        counts[classification if witness is not None else 'infeasible'] += 1

    t = (1, 0, 0)
    for c, d, dd in product((0, 1), repeat=3):
        m, base, _, current, following, rows = raw_reference((0, c, d, dd))
        rows += [minus(t, const(2))]
        for height, bit, switch in product(heights(c, d), (0, 1), (-1, 0, 1)):
            next_height = 2*(d+bit-1)-height
            present = plus(current, times(height, t))
            proposed = plus(following, times(next_height, t))
            constraints = rows+digit(present, base)
            constraints += (eq(proposed, const(-1) if switch > 0 else base)
                            if switch else digit(proposed, base))
            if not switch and next_height in heights(d, dd):
                kind = 'normal'
            elif (switch, d, dd, next_height) in ((1, 0, 0, -1), (-1, 1, 1, 1)):
                kind = 'dead_endpoint'
            elif (switch, d, dd, next_height) in ((1, 0, 1, -3), (-1, 1, 0, 3)):
                kind = 'forbidden_orbit_landmark'
            else:
                kind = 'excluded'
            check((c, d, dd, height, bit, switch), kind, constraints, next_height)
    assert cursor == 96
    base, modulus = plus(times(4, t), const(1)), plus(times(4, t), const(2))
    lower = [minus(t, const(2))]
    for c, bit, switch in product((0, 1), (0, 1), (-1, 0, 1)):
        next_height = 2*c-1+2*(c+bit-1)
        target = plus(times(2+next_height, t), times(switch, modulus))
        constraints = lower+(eq(target, base if switch > 0 else const(-1))
                             if switch else digit(target, base))
        check(('pulse_entry', c, bit, switch),
              'entry' if not switch and bit == 1-c else 'excluded',
              constraints, next_height)
    for c in (0, 1):
        check(('old_switch_at_precritical', c), 'excluded',
              lower+eq(times(1+2*c, t), plus(times(2, t), const(2*c-1))))
    for complement in (0, 1):
        for height, bit in product(heights(0, 1) if complement else heights(1, 0), (0, 1)):
            next_height = 2*(complement+bit-1)-height
            root = plus(times(4, t), const(-1)) if complement else const(1)
            target = plus(root, times(next_height, t))
            check(('barrier', complement, height, bit), 'excluded',
                  lower+digit(target, base), next_height)
    assert cursor == len(data['cases']) == 118
    assert data['feasibility_counts'] == dict(sorted(counts.items()))
    assert sum(row['integer_witness'] is not None for row in data['cases'][:96]) == 30
    expected_dead = []
    for switch, bit in product((-1, 1), (0, 1)):
        coefficient = 3-2*bit if switch > 0 else 1+2*bit
        assert coefficient >= 1
        expected_dead.append([switch, bit, coefficient])
    assert data['dead_endpoint_violation_coefficients'] == expected_dead
    assert data['parameter_scope'] == 'all integers t>=2 and k, with b=4t+1; no upper bounds'
    assert data['finite_sampling_used_as_proof'] is False
    # Verify the affine coordinate identities, not just numerical instances.
    modulus = plus(times(8, t), const(9))
    w_b, w_c = plus(times(-1, t), const(-3)), plus(t, const(3))
    assert plus(times(8, w_b), const(15)) == times(-1, modulus)
    assert plus(times(8, w_c), const(-15)) == modulus
    return dict(counts)


def patterns(base, walk):
    sites = [(i, 2*row['state'][0]-1) for i, row in enumerate(walk)
             if row['second_sum'] == base-1]
    answer = []
    for flags in product((False, True), repeat=len(sites)):
        if not any(flags):
            continue
        word = [row['input_symbol'] for row in walk]
        chosen = []
        for take, (phase, sign) in zip(flags, sites):
            if take:
                chosen.append(phase)
                word[phase-1] += (base//2)*sign
                word[phase] += (base//2)*sign
        answer.append((chosen, word))
    return sites, answer


def raw_product(base, word):
    """Build the lower graph and its full inverse product using raw digits."""
    lower, links = [list(ROOTS)], []
    for output in word:
        next_states, rows = set(), set()
        for source, carry in enumerate(lower[-1]):
            for symbol, target in raw_edges(base, carry, output):
                next_states.add(target)
                rows.add((source, symbol, target))
        next_states = sorted(next_states)
        index = {carry: i for i, carry in enumerate(next_states)}
        links.append(sorted((source, symbol, index[target]) for source, symbol, target in rows))
        lower.append(next_states)
    live = [set() for _ in lower]
    live[-1] = set(range(len(lower[-1])))
    for phase in range(len(word)-1, -1, -1):
        live[phase] = {source for source, _, target in links[phase] if target in live[phase+1]}
    layers = [sorted((j, carry) for j in live[0] for carry in ROOTS)]
    edges = []
    for phase, lower_edges in enumerate(links):
        source_edges = defaultdict(list)
        for a, symbol, z in lower_edges:
            if z in live[phase+1]:
                source_edges[a].append((symbol, z))
        following, rows = set(), set()
        for source, (lower_index, carry) in enumerate(layers[-1]):
            for output, lower_target in source_edges[lower_index]:
                for symbol, target in raw_edges(base, carry, output):
                    pair = (lower_target, target)
                    following.add(pair)
                    rows.add((source, symbol, output, pair))
        following = sorted(following)
        index = {pair: i for i, pair in enumerate(following)}
        edges.append(sorted((a, x, y, index[z]) for a, x, y, z in rows))
        layers.append(following)
    canonical = json.dumps({'layers': layers, 'edges': edges}, separators=(',', ':')).encode()
    return {'lower_layer_state_counts': list(map(len, lower)),
            'product_layer_state_counts': list(map(len, layers)),
            'product_edge_counts': list(map(len, edges)),
            'complete_double_predecessor_states': len(layers[-1]),
            'first_empty_phase': next((i for i, row in enumerate(layers) if not row), None),
            'canonical_graph_digest': sha256(canonical).hexdigest()}


def check_control(saved):
    base = saved['base']
    walk = root_cycle(base)
    sites, words = patterns(base, walk)
    assert saved['pair_count'] == len(walk)
    assert saved['critical_sites'] == [list(row) for row in sites]
    modulus, coordinate = 2*base+7, [row['coordinate'] for row in walk]
    barrier = next((i for i, w in enumerate(coordinate)
                    if (w+coordinate[0]) % modulus == 0), None)
    assert saved['complementary_root_phase'] == barrier
    if sites:
        assert gcd(3, modulus) == gcd(5, modulus) == 1
        assert all((8*w-15) % modulus and (8*w+15) % modulus for w in coordinate)
        assert base > 9
    if len(sites) == 2:
        assert barrier*2 == len(walk)
        assert sites[1][0]-sites[0][0] == barrier
        assert sites[0][0] < barrier < sites[1][0]
        assert walk[barrier]['state'][:2] == (1, 1)
        assert walk[barrier]['state'][4] == base-2
    assert len(saved['nonstationary_patterns']) == len(words)
    for row, (chosen, word) in zip(saved['nonstationary_patterns'], words):
        assert row['selected_critical_phases'] == chosen
        actual = raw_product(base, word)
        assert {k: v for k, v in row.items() if k != 'selected_critical_phases'} == actual
        assert actual['complete_double_predecessor_states'] == 0
    raw_edges.cache_clear()
    return len(words)


def check_dead_witness(saved):
    base = saved['base']
    assert base == 185
    walk, length = root_cycle(base), saved['prefix_length']
    lower = [(row[0], tuple(row[1]), tuple(row[2]), row[3]) for row in saved['lower_states']]
    inputs, bits = saved['lower_input_word'], saved['lower_bit_word']
    assert len(lower) == len(walk)+1 and len(inputs) == len(bits) == len(walk)
    assert lower[0][2] in ROOTS
    output = [row['input_symbol']+(base//2)*(bit+row['state'][1]-1)
              for row, bit in zip(walk, bits)]
    _, permitted = patterns(base, walk)
    assert output in [word for _, word in permitted]
    for i, symbol in enumerate(inputs):
        assert (symbol, lower[i+1][2]) in raw_edges(base, lower[i][2], output[i])
        assert lower[i+1][0] == bits[i]+walk[i]['state'][1]-1-lower[i][0]
    carry = list(map(tuple, saved['outer_carries']))
    assert len(carry) == length+1 and carry[0] in ROOTS
    assert len(saved['outer_input_prefix']) == length
    height = 0
    for i, symbol in enumerate(saved['outer_input_prefix']):
        assert (symbol, carry[i+1]) in raw_edges(base, carry[i], inputs[i])
        height = lower[i+1][0]+2*(walk[i]['state'][1]+lower[i][2][3]-1)-height
    ref = walk[length]['state']
    r, rho = ref[4]+ref[1]-ref[0], carry[-1][4]+carry[-1][2]-carry[-1][3]
    assert (length, r, height, rho) == (40, 45, -1, 185)
    assert saved['reference_r'] == r and saved['height'] == height
    assert saved['actual_normalized_carry'] == rho
    assert saved['naive_exact_normalized_carry'] == r+(base//4)*height == -1
    assert saved['lift_quotient'] == (rho-r-(base//4)*height)//(base+1) == 1
    assert raw_edges(base, carry[-1], inputs[length]) == ()
    assert saved['lower_path_complete_and_avoids_S'] is True
    assert saved['outer_complete_path_asserted'] is False
    assert saved['finite_center_realizability_asserted'] is False
    assert saved['complete_third_avoiding_accepting_states'] == 0
    raw_edges.cache_clear()


def verify(data, bindings=True):
    if bindings:
        assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3214
        assert set(data['source_hashes']) == BOUND_FILES
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    assert data['schema'] == 'odd-pulse-double-preimages-v1'
    assert data['uniform_nonstationary_pulse_double_preimage_emptiness'] is True
    assert data['uniform_third_avoidance_emptiness'] is True
    assert data['inverse_prefix_languages_stabilize_at_depth'] == 2
    assert data['base_class'] == 'stationary-positive b=1 mod4 above5'
    assert data['all_reached_third_prefixes_have_zero_quotient'] is False
    assert data['all_width_finite_center_termination_asserted'] is False
    assert data['ordinary_lychrel_existence_asserted'] is False
    counts = verify_symbolic(data['symbolic'])
    expected = [base for base in range(9, 2002, 4) if positive_odd_base(base)]
    assert [row['base'] for row in data['controls']] == expected
    number = sum(check_control(row) for row in data['controls'])
    check_dead_witness(data['dead_reached_prefix_witness'])
    return {'status': 'odd_pulse_double_preimages_independently_verified',
            'control_bases': len(expected),
            'critical_control_bases': sum(bool(row['critical_sites']) for row in data['controls']),
            'exact_double_predecessor_graphs': number,
            'affine_cases': 118, 'normal_transition_cases': 96,
            'feasible_normal_transition_cases': 30,
            'unbounded_infeasible_systems': counts['infeasible'],
            'uniform_third_avoidance_emptiness_verified': True,
            'inverse_prefix_languages_stabilize_at_depth': 2,
            'dead_reached_prefix_counterexample_verified': True,
            'finite_center_termination_asserted': False}


def main():
    data = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    report = verify(data) | {
        'certificate': CERTIFICATE, 'certificate_sha256': sha256((ROOT/CERTIFICATE).read_bytes()).hexdigest(),
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': 3214, 'source_hashes': data['source_hashes']}
    (ROOT/'results/odd_pulse_double_preimages_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'source_hashes'}))


if __name__ == '__main__':
    main()
