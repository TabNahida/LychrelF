"""Independently audit every finite-defect edge and its termination argument."""

from collections import deque
from functools import lru_cache
from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/even_core_checkpoint_verification.json'
CHECKPOINT_SHA = 'f0aba0f28fafe3c203de7f72b7cd9360e683ca54aa65e53a78fcb56862ec18e5'
CERTIFICATE = 'results/quaternary_buffer_fronts_certificate.json.gz'
S = (2, 1, 4)


@lru_cache(None)
def independent_edges(state, symbol):
    c, d, e, f, pending = state
    answers = set()
    for low_z, high_z, low_f, high_f in product((0, 1), repeat=4):
        u = symbol+c-4*low_z
        v = symbol+high_z-4*d
        a = u+v+e-4*low_f
        z = u+v+high_f-4*f
        if all(0 <= digit < 4 for digit in (u, v, a, z)):
            answers.add((a+pending, (low_z, high_z, low_f, high_f, z)))
    return answers


def paths(word):
    possible = {((1, 0, 0, carry, carry), ()) for carry in (0, 1)}
    for symbol in word:
        possible = {(target, emitted+(output,)) for source, emitted in possible
                    for output, target in independent_edges(source, symbol)}
        assert len(possible) <= 20000
    return possible


def independent_ranks(count, edges):
    """Remove sinks, rejecting every residual directed cycle."""
    outgoing = [set() for _ in range(count)]
    previous = [set() for _ in range(count)]
    for source, target in edges:
        outgoing[source].add(target)
        previous[target].add(source)
    left = [len(row) for row in outgoing]
    queue = deque(i for i, degree in enumerate(left) if degree == 0)
    ranks, visited = [0]*count, 0
    while queue:
        target = queue.popleft()
        visited += 1
        for source in previous[target]:
            ranks[source] = max(ranks[source], ranks[target]+1)
            left[source] -= 1
            if left[source] == 0:
                queue.append(source)
    assert visited == count, 'a directed cycle remains'
    return ranks


def reachable(count, starts, edges):
    following = [[] for _ in range(count)]
    for source, target in edges:
        following[source].append(target)
    seen, queue = set(starts), list(starts)
    for source in queue:
        for target in following[source]:
            if target not in seen:
                seen.add(target)
                queue.append(target)
    return seen


def check_profiles(saved):
    assert [row['pairs'] for row in saved] == list(range(1, 7))
    profiles = []
    for pairs, row in enumerate(saved, 1):
        word = tuple(S[i % 3] for i in range(pairs))
        possible = paths(word)
        assert possible and all(output[:-1] == word[:-1] for _, output in possible)
        profile = {(state, output[-1]) for state, output in possible}
        stored = [(tuple(state), output) for state, output in row['state_and_last_output']]
        assert len(stored) == len(set(stored)) == 4 and set(stored) == profile
        assert tuple(row['forced_output_prefix']) == word[:-1]
        profiles.append(profile)
    assert all(profiles[i] == profiles[i+3] for i in range(3))
    return {'initial_profiles_checked': 3, 'repeated_profiles_checked': 3,
            'states_and_last_outputs_per_profile': 4}


def following_front(phase, defect, radius):
    word = tuple(S[i % 3] for i in range(radius))+defect
    answers = set()
    for _, output in paths(word):
        mismatch = next((i for i, symbol in enumerate(output) if symbol != S[i % 3]), len(output))
        assert radius-mismatch in (0, 1)
        target = mismatch % 3, output[mismatch:mismatch+4]
        assert len(target[1]) == 4
        answers.add((target, radius-mismatch))
    return answers


def check_front(graph):
    states = [(phase, tuple(word)) for phase, word in graph['states']]
    index = {state: i for i, state in enumerate(states)}
    assert len(states) == len(index) == 199
    assert states[0] == (0, (3, 3, 1, 1)) and graph['starts'] == [0]
    assert graph['tracked_defect_pairs'] == 4 and graph['representative_radius'] == '6 + phase'
    assert graph['complete'] is True
    expected = set()
    for source, (phase, defect) in enumerate(states):
        assert phase in (0, 1, 2) and len(defect) == 4
        assert all(0 <= s <= 6 for s in defect) and defect[0] != S[phase]
        following = following_front(phase, defect, 6+phase)
        # Explicitly verify the p=1,2,3 representatives as a control on the
        # periodic-profile argument, including the retained last output.
        assert following_front(phase, defect, phase or 3) == following
        for target, decrease in following:
            assert target in index
            expected.add((source, index[target], decrease))
    actual = [tuple(edge) for edge in graph['edges']]
    assert len(actual) == len(set(actual)) == 362 and set(actual) == expected
    assert reachable(len(states), [0], [(a, z) for a, z, _ in actual]) == set(range(len(states)))
    zero_edges = [(a, z) for a, z, decrease in actual if decrease == 0]
    assert len(zero_edges) == 196
    ranks = independent_ranks(len(states), zero_edges)
    assert ranks == graph['zero_decrease_ranks']
    assert max(ranks) == graph['maximum_zero_decrease_path'] == 2
    return {'states': len(states), 'edges': len(actual), 'zero_decrease_edges': len(zero_edges),
            'maximum_zero_decrease_path': 2, 'small_positive_prefix_representatives_checked': len(states)}


def check_terminal(graph, front):
    states = [tuple(word) for word in graph['states']]
    index = {word: i for i, word in enumerate(states)}
    assert len(states) == len(index) == 60 and graph['complete'] is True
    expected_starts = {tuple(word) for phase, word in front['states'] if phase == 0}
    assert len(graph['starts']) == len(set(graph['starts'])) == 60
    assert {states[i] for i in graph['starts']} == expected_starts
    expected = set()
    for source, word in enumerate(states):
        for _, output in paths(word):
            assert output in index
            expected.add((source, index[output]))
    actual = [tuple(edge) for edge in graph['edges']]
    assert len(actual) == len(set(actual)) == 52 and set(actual) == expected
    assert reachable(len(states), graph['starts'], actual) == set(range(len(states)))
    ranks = independent_ranks(len(states), actual)
    assert ranks == graph['ranks'] and max(ranks) == graph['maximum_successful_maps'] == 1
    return {'states': len(states), 'edges': len(actual), 'maximum_successful_maps': 1}


def reverse(value, width):
    return sum((value//4**i % 4)*4**(width-1-i) for i in range(width))


def actual_step(value, width):
    h = value+reverse(value, width)+1
    return None if h >= 4**width else (h+reverse(h, width), width+1)


def radial(value, width):
    return [value//4**i % 4+value//4**(width-1-i) % 4 for i in range((width+1)//2)]


def check_initialization(row):
    assert row['repetitions'] == 7 and row['maps'] == 52 and len(row['trace']) == 53
    value, width = int('001'*7+'2'+'312'*7, 4), 43
    for time, saved in enumerate(row['trace']):
        current = radial(value, width)
        assert saved == {'width': width, 'radial': current}
        if time < 52:
            assert current[0] == 2
            following = actual_step(value, width)
            assert following is not None
            value, width = following
    assert width == 95 and radial(value, width)[:4] == [3, 3, 1, 1]
    return {'repetitions': 7, 'successful_maps_replayed': 52, 'final_width': 95,
            'final_defect_prefix': [3, 3, 1, 1]}


def finite_controls(certificate):
    def value_from_radial(sums, width):
        pairs = width//2
        value = sum(min(sums[i], 3)*4**i+max(0, sums[i]-3)*4**(width-1-i)
                    for i in range(pairs))
        return value+(sums[-1]//2*4**pairs if width % 2 else 0)

    padding_controls = 0
    for pairs in range(1, 5):
        for tail in product(range(7), repeat=pairs-1):
            for center in (None, 0, 2, 4, 6):
                sums = (2,)+tail+(() if center is None else (center,))
                width = 2*pairs+int(center is not None)
                original = actual_step(value_from_radial(sums, width), width)
                padded = actual_step(value_from_radial(S+sums, width+6), width+6)
                assert original is not None and padded is not None
                assert radial(*padded) == list(S)+radial(*original)
                padding_controls += 1
    lifetimes = []
    for k in range(1, 9):
        word = '001'*k+'2'+'312'*k
        value, width, steps = int(word, 4), len(word), 0
        while (following := actual_step(value, width)) is not None:
            value, width = following
            steps += 1
            assert steps < 1024
        lifetimes.append([k, steps])
    assert lifetimes == certificate['finite_seed_lifetimes']
    assert [steps for _, steps in lifetimes] == [12, 19, 26, 33, 39, 46, 53, 59]
    assert padding_controls == 2000
    return {'literal_padding_identity_controls': padding_controls,
            'finite_seed_lifetimes': lifetimes, 'exact_lifetime_fit_extrapolated': False}


def validate(certificate, controls=True):
    assert certificate['schema'] == 'quaternary-buffer-fronts-v1' and certificate['base'] == 4
    assert certificate['state_cap'] == 1000 and certificate['path_cap'] == 20000
    assert tuple(certificate['stationary_pattern']) == S
    profiles = check_profiles(certificate['boundary_profiles'])
    front = check_front(certificate['front_graph'])
    terminal = check_terminal(certificate['terminal_graph'], certificate['front_graph'])
    initialization = check_initialization(certificate['initialization'])
    assert certificate['upper_bound'] == {
        'minimum_repetitions': 7, 'slope': 9, 'intercept': -10,
        'after_initialization_prefix': [3, -21], 'after_initialization_width': [6, 53],
        'width_minus_twice_prefix': 95, 'further_maps_bound': '3*p+1'}
    assert certificate['lower_bound'] == {'slope': 3, 'uses_frozen_stationary_buffer_theorem': True}
    assert certificate['every_explicit_family_seed_eventually_exits'] is True
    for field in ('every_finite_quaternary_plateau_terminates_asserted',
                  'exact_lifetime_formula_asserted', 'ordinary_lychrel_existence_asserted'):
        assert certificate[field] is False
    return {'boundary_profiles': profiles, 'front_graph': front, 'terminal_graph': terminal,
            'initialization': initialization, 'finite_controls': finite_controls(certificate) if controls else None,
            'imports_new_producer_arithmetic': False,
            'lifetime_upper_bound_for_k_at_least_7': '9*k-10',
            'all_explicit_family_seeds_eventually_exit': True,
            'all_finite_quaternary_plateaus_classified': False}


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1040
    certificate = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    assert certificate['checkpoint'] == CHECKPOINT and certificate['checkpoint_sha256'] == CHECKPOINT_SHA
    assert certificate['preserved_non_overview_bindings'] == 1040
    for name, expected in certificate['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    result = validate(certificate)
    report = {'status': 'quaternary_buffer_family_termination_independently_verified',
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': 1040, 'certificate': CERTIFICATE,
              'certificate_sha256': sha256((ROOT/CERTIFICATE).read_bytes()).hexdigest(),
              'source_hashes': certificate['source_hashes'], **result}
    (ROOT/'results/quaternary_buffer_fronts_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: value for key, value in report.items() if key != 'source_hashes'}))


if __name__ == '__main__':
    main()
