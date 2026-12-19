"""Audit the core embedding using independent digit carries and orbit arithmetic.

This validator never imports the new producer or its arithmetic module.
The old preserve helper is used only for frozen checkpoint hash bindings.
"""

from collections import deque
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/radial_checkpoint_verification.json'
CHECKPOINT_SHA = '1363f8e2cb4f50c86231f18a652fef903e4bab55baff5f2fb8620a7505d7903c'
CERTIFICATE = 'results/quaternary_core_embedding_certificate.json.gz'


def digits(value, width):
    return [value//4**i % 4 for i in range(width)]


def integer(word):
    return sum(digit*4**i for i, digit in enumerate(word))


def add_columns(left, right, carry):
    result = []
    for low, high in zip(left, right):
        total = low+high+carry
        result.append(total % 4)
        carry = int(total >= 4)
    return result, carry


def independent_edges(state, width):
    """Compute flanks by single-digit columns instead of block equations."""
    left, right = (digits(x, width) for x in state)
    lower, alpha = add_columns(right, left[::-1], 1)
    result = []
    for delta in (0, 1):
        higher, overflow = add_columns(left, right[::-1], delta)
        if overflow:
            continue
        final_lower, beta = add_columns(lower, higher[::-1], 0)
        for epsilon in (0, 1):
            final_higher, last = add_columns(higher, lower[::-1], epsilon)
            extended = final_higher+[last]
            result.append(((integer(extended[1:]), integer(final_lower)),
                           {'alpha': alpha, 'delta': delta, 'beta': beta,
                            'epsilon': epsilon, 'offset': extended[0]}))
    return result


def check_graph(graph, kind):
    width, start, critical, count, edge_count = {
        'short': (2, (5, 1), (5, 1), 15, 32),
        'long': (3, (23, 33), (23, 1), 52, 118),
    }[kind]
    assert graph['flank_width'] == width and graph['starts'] == [0]
    assert graph['complete'] is True
    assert graph['arbitrary_center_branch_choices_are_relaxed'] is True
    states = [tuple(q) for q in graph['states']]
    index = {q: i for i, q in enumerate(states)}
    assert len(states) == len(index) == count and states[0] == start
    assert graph['critical_index'] == index[critical]
    found, queue, expected = {start}, deque([start]), []
    while queue:
        source = queue.popleft()
        for target, labels in independent_edges(source, width):
            assert target in index
            expected.append((index[source], index[target], tuple(sorted(labels.items()))))
            if target not in found:
                found.add(target)
                queue.append(target)
    actual = [(a, b, tuple(sorted(labels.items()))) for a, b, labels in graph['edges']]
    assert len(actual) == len(set(actual)) == edge_count
    assert set(actual) == set(expected) and found == set(states)
    adjacency = [set() for _ in states]
    for a, b, _ in actual:
        adjacency[a].add(b)
    closure = [set(row) for row in adjacency]
    for k in range(count):
        for source in range(count):
            if k in closure[source]:
                closure[source].update(closure[k])
    assert [i for i in range(count) if i in closure[i]] == [index[critical]]
    loops = [i for i, (a, b, _) in enumerate(actual) if a == b]
    assert loops == graph['self_loop_indices'] and len(loops) == 1
    assert dict(actual[loops[0]][2]) == {
        'alpha': 0, 'delta': 1, 'beta': 1, 'epsilon': 0, 'offset': 3}
    ranks = {}
    while len(ranks) < count:
        new = {}
        for source in set(range(count))-ranks.keys():
            targets = adjacency[source]-{source}
            if all(target in ranks for target in targets):
                new[source] = max((ranks[t]+1 for t in targets), default=0)
        assert new, 'an unexpected off-loop cycle remains'
        ranks.update(new)
    assert graph['off_loop_ranks'] == [ranks[i] for i in range(count)]
    assert ranks[index[critical]] == 5
    central_target, image_target = ((5, 13), (6, 1)) if kind == 'short' else ((23, 45), (24, 1))
    for a, b, labels in graph['edges']:
        if a != index[critical] or b == a:
            continue
        assert states[b] == (central_target if labels['delta'] == 0 else image_target)
        assert labels['delta'] == 0 or labels['epsilon'] == 1
    assert ranks[index[central_target]] == (2 if kind == 'short' else 1)
    assert ranks[index[image_target]] == 4
    if kind == 'long':
        assert (23, 17) not in found
    return {'states': count, 'edges': edge_count, 'cyclic_vertices': [list(critical)],
            'self_loops': 1, 'maximum_off_loop_rank': max(ranks.values()),
            'critical_off_loop_rank': 5, 'complete_reachability_checked': True,
            'per_digit_arithmetic_reconstruction': True}


def reverse(value, width):
    return integer(digits(value, width)[::-1])


def plateau(value, width):
    first, overflow = add_columns(digits(value, width), digits(value, width)[::-1], 1)
    if overflow:
        return None
    output, final = add_columns(first, first[::-1], 0)
    return integer(output+[final]), width+1


def core(value, width):
    intermediate = value+4*reverse(value, width)+3-4**width
    if intermediate < 0 or intermediate >= 4**(width+1):
        return None, 'central'
    word = digits(intermediate, width+1)
    output, carry = add_columns(word, word[::-1], 1)
    if carry:
        return None, 'image'
    return (integer(output), width+1), None


def wrap(value, width, kind):
    # Literal digit concatenation, independent of producer scalar constants.
    left, right = {'short': ('113', '01'), 'long': ('1133', '001'),
                   'stationary': ('113', '101'), 'exit': ('113', '201')}[kind]
    word = list(map(int, right[::-1]))+digits(value, width)+list(map(int, left[::-1]))
    return integer(word), len(word)


def lifetime(state, cap=256):
    for steps in range(cap):
        following = plateau(*state)
        if following is None:
            return steps
        state = following
    raise AssertionError('the bounded plateau control reached its unchanged cap')


def check_scalar_controls(certificate):
    total, successes = 0, 0
    for name in ('short_graph', 'long_graph'):
        graph = certificate[name]
        k = graph['flank_width']
        for source, (left, right) in enumerate(graph['states']):
            for m in range(4):
                power = 4**m
                for x in range(power):
                    total += 1
                    original = left*4**(m+k)+4**k*x+right
                    actual = plateau(original, m+2*k)
                    # Select the actual center carries, never graph guesses.
                    low, alpha = add_columns(digits(right, k), digits(left, k)[::-1], 1)
                    center, delta = add_columns(digits(x, m), digits(x, m)[::-1], alpha)
                    high, overflow = add_columns(digits(left, k), digits(right, k)[::-1], delta)
                    if overflow:
                        assert actual is None
                        continue
                    final_low, beta = add_columns(low, high[::-1], 0)
                    final_center, epsilon = add_columns(center, center[::-1], beta)
                    final_high, top = add_columns(high, low[::-1], epsilon)
                    expected = integer(final_low+final_center+final_high+[top]), m+2*k+1
                    assert actual == expected
                    matching = [(a, b, p) for a, b, p in graph['edges'] if a == source
                                and p['delta'] == delta and p['epsilon'] == epsilon]
                    assert len(matching) == 1
                    _, target, labels = matching[0]
                    assert graph['states'][target] == [integer(final_high[1:]+[top]), integer(final_low)]
                    assert labels == {'alpha': alpha, 'delta': delta, 'beta': beta,
                                      'epsilon': epsilon, 'offset': final_high[0]}
                    successes += 1
    inputs, overflow_controls, defined_controls, compression_controls = 0, 0, 0, 0
    for width in range(8):
        power = 4**width
        for value in range(power):
            inputs += 1
            inner = plateau(value, width)
            stationary = plateau(*wrap(value, width, 'stationary'))
            if inner is None:
                j = value+reverse(value, width)+1-power
                y = power+j+reverse(j, width)
                assert stationary == wrap(y, width+1, 'exit')
                overflow_controls += 1
            else:
                assert stationary == wrap(*inner, 'stationary')
                compressed, failure = core(4*value+1, width+1)
                assert failure is None and compressed == (4*inner[0]+1, inner[1]+1)
                compression_controls += 1
            following, failure = core(value, width)
            # Q = Q0(E) and the frozen exact-domain padding rule.
            padded = 3*4**(width+1)+4*value, width+2
            assert wrap(value, width, 'long') == wrap(*padded, 'short')
            padded_following, padded_failure = core(*padded)
            assert padded_failure == failure
            if following is not None:
                assert padded_following == (3*4**(following[1]+1)+4*following[0], following[1]+2)
                for kind in ('short', 'long'):
                    assert plateau(*wrap(value, width, kind)) == wrap(*following, kind)
                defined_controls += 1
            else:
                for kind in ('short', 'long'):
                    residual = lifetime(wrap(value, width, kind))
                    assert 1 <= residual <= 5
                    if failure == 'central':
                        assert residual == 2
    assert inputs == 21845 and overflow_controls == 10965 and defined_controls == 12005
    assert compression_controls == 10880
    return {'all_graph_center_inputs_widths_zero_through_three': total,
            'successful_graph_transition_controls': successes,
            'scalar_inputs_widths_zero_through_seven': inputs,
            'stationary_exit_formula_controls': overflow_controls,
            'defined_core_embedding_controls_per_embedding': defined_controls,
            'compression_identity_controls': compression_controls,
            'E_padding_domain_controls': inputs}


def check_orbit_controls(saved):
    assert saved['maximum_input_width'] == 6 and saved['diagnostic_cap'] == 256
    assert saved['complete_within_input_range'] is True
    reconstructed = {}
    for kind in ('short', 'long'):
        count, maximum, histogram, initial, witnesses = 0, 0, {}, {}, {}
        for width in range(7):
            for value in range(4**width):
                state, steps = (value, width), 0
                while True:
                    following, failure = core(*state)
                    if following is None:
                        break
                    assert plateau(*wrap(*state, kind)) == wrap(*following, kind)
                    state, steps = following, steps+1
                    assert steps < 256
                residual = lifetime(wrap(*state, kind))
                full = lifetime(wrap(value, width, kind))
                assert full == steps+residual and 1 <= residual <= 5
                if failure == 'central':
                    assert residual == 2
                count, maximum = count+1, max(maximum, steps)
                key = f'{failure}:{residual}'
                histogram[key] = histogram.get(key, 0)+1
                if steps == 0:
                    initial[key] = initial.get(key, 0)+1
                witnesses.setdefault(key, {'value': value, 'width': width,
                                           'core_lifetime': steps, 'embedded_lifetime': full})
        reconstructed[kind] = {'inputs': count, 'maximum_core_lifetime': maximum,
                               'residual_histogram': histogram, 'initial_failure_histogram': initial,
                               'witnesses': witnesses}
    assert reconstructed == saved['embeddings']
    return {'inputs_per_embedding': 5461, 'embeddings_checked': 2,
            'maximum_core_lifetime': 10, 'T_zero_and_empty_word_checked': True,
            'full_lifetimes_replayed': 10922}


def validate(certificate, controls=True):
    assert certificate['schema'] == 'quaternary-core-embedding-v1' and certificate['base'] == 4
    assert certificate['retained_leading_zeros'] is True and certificate['empty_word_included'] is True
    assert certificate['wrappers'] == {'short': '113 X 01', 'long': '1133 X 001',
                                       'stationary': '113 X 101', 'exit': '113 X 201'}
    assert certificate['core_definition'] == {
        'intermediate': 'x + 4*R_n(x) + 3 - 4^n', 'output': 'z + R_(n+1)(z) + 1',
        'output_width_increment': 1,
        'domain': '0 <= z < 4^(n+1) and output < 4^(n+1)', 'normalization_performed': False}
    assert certificate['lifetime_bounds'] == {
        'successful_core_maps': 'T', 'minimum_additional_plateau_maps': 1,
        'maximum_additional_plateau_maps': 5, 'central_failure_additional_maps': 2,
        'initial_failure_T_zero_included': True}
    assert certificate['indefinite_survival_equivalence'] == {
        'embedded_source_and_raw_core': True, 'existence_of_finite_seed_plateau_and_raw_core': True,
        'normalized_core_via_frozen_E_padding': True}
    for field in ('ordinary_lychrel_existence_asserted', 'one_fixed_finite_seed_infinite_survival_asserted',
                  'universal_plateau_termination_asserted', 'uniform_C_wrapper_overhead_asserted',
                  'image_failure_residual_exactly_four_or_five_asserted'):
        assert certificate[field] is False
    short = check_graph(certificate['short_graph'], 'short')
    long = check_graph(certificate['long_graph'], 'long')
    return {'short_graph': short, 'long_graph': long,
            'scalar_controls': check_scalar_controls(certificate) if controls else None,
            'orbit_controls': check_orbit_controls(certificate['orbit_controls']) if controls else None,
            'imports_new_producer_arithmetic': False,
            'indefinite_survival_reduction_verified': True,
            'infinite_finite_seed_orbit_existence_proved': False,
            'universal_termination_proved': False}


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1068
    certificate = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    assert certificate['checkpoint'] == CHECKPOINT and certificate['checkpoint_sha256'] == CHECKPOINT_SHA
    assert certificate['preserved_non_overview_bindings'] == 1068
    required = {'lychrelf/quaternary_core_embedding.py', 'scripts/certify_quaternary_core_embedding.py',
                'scripts/validate_quaternary_core_embedding.py', 'tests/test_quaternary_core_embedding.py',
                'docs/quaternary-core-embedding.md', 'docs/long-core-returns.md',
                'docs/one-digit-plateaus.md', 'lychrelf/radial_plateau.py',
                'scripts/validate_binary_guarded_returns.py', CHECKPOINT}
    assert set(certificate['source_hashes']) == required
    for name, expected in certificate['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    result = validate(certificate)
    report = {'schema': 'quaternary-core-embedding-validation-v1',
              'status': 'quaternary_core_embedding_independently_verified',
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': 1068, 'certificate': CERTIFICATE,
              'certificate_sha256': sha256((ROOT/CERTIFICATE).read_bytes()).hexdigest(),
              'source_hashes': certificate['source_hashes'],
              'ordinary_lychrel_existence_asserted': False,
              'one_fixed_finite_seed_infinite_survival_asserted': False, **result}
    (ROOT/'results/quaternary_core_embedding_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: value for key, value in report.items() if key != 'source_hashes'}))


if __name__ == '__main__':
    main()
