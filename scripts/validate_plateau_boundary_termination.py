"""Independently replay literal columns, image prefixes, graphs, and all short inputs."""
from collections import Counter
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_flexible_returns import check_components
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/inverse_checkpoint_verification.json'
CHECKPOINT_SHA = '6dc3a139318a1b4435ace383c72c31e5fd853de2331c6a9cb2e06b928c7bc33c'


def digits(value, width, base):
    return [(value // base**i) % base for i in range(width)]


def value_of(word, base):
    return sum(digit * base**i for i, digit in enumerate(word))


def add_columns(left, right, carry, base):
    output = []
    for x, y in zip(left, right):
        carry, digit = divmod(x+y+carry, base)
        output.append(digit)
    return output, carry


def boundary_targets(state, radius, base):
    low, high = [digits(value, radius, base) for value in state]
    first_low, _ = add_columns(low, high[::-1], 1, base)
    targets = set()
    for inward in (0, 1):
        first_high, overflow = add_columns(high, low[::-1], inward, base)
        if overflow:
            continue
        next_low, _ = add_columns(first_low, first_high[::-1], 0, base)
        for second_inward in (0, 1):
            next_high, overflow = add_columns(first_high, first_low[::-1], second_inward, base)
            targets.add((value_of(next_low, base), value_of(next_high[1:]+[overflow], base)))
    return targets


@lru_cache(None)
def prefix_successors(base, configuration, output_pair):
    low_carry, outer_high_carry, pending = configuration
    low_output, high_output = output_pair
    if high_output != pending:
        return frozenset()
    result = set()
    # Enumerate source digits, rather than invert the producer's pair-sum formula.
    for x in range(base):
        for y in range(base):
            next_low_carry, low_digit = divmod(x+y+low_carry, base)
            if low_digit != low_output:
                continue
            for inward in (0, 1):
                carry, high_digit = divmod(x+y+inward, base)
                if carry == outer_high_carry:
                    result.add((next_low_carry, inward, high_digit))
    return frozenset(result)


def image_prefix(state, radius, base):
    low = digits(state[0], radius, base)
    high = digits(state[1], radius, base)[::-1]
    current = {(0, 0, 0), (0, 1, 1)}
    for pair in zip(low, high):
        current = {target for source in current for target in prefix_successors(base, source, pair)}
    return bool(current)


def component_bounds(layers, base):
    child, summaries = None, []
    for layer in reversed(layers):
        vertices = {tuple(state): i for i, state in enumerate(layer['states'])}
        member = {v: i for i, part in enumerate(layer['components']) for v in part}
        cyclic = {member[v] for v in layer['retained_indices']}
        costs = [0] * len(layer['components'])
        parents = []
        if child is not None:
            next_layer, next_distances = child
            for part, distance in zip(next_layer['components'], next_distances):
                projected = set()
                for vertex in part:
                    low, high = next_layer['states'][vertex]
                    state = (low % base**layer['width'], high // base)
                    projected.add(member[vertices[state]])
                assert len(projected) == 1
                parent = projected.pop()
                assert parent in cyclic
                parents.append(parent)
                costs[parent] = max(costs[parent], distance)
        incoming = [set() for _ in costs]
        for source, target in layer['edges']:
            if member[source] != member[target]:
                incoming[member[target]].add(member[source])
        distances = [None] * len(costs)
        for target in sorted(range(len(costs)), key=lambda i: layer['component_ranks'][i]):
            assert all(distances[source] is not None for source in incoming[target])
            distances[target] = costs[target] + max([0]+[distances[source]+1 for source in incoming[target]])
        bound = max(distances, default=0)
        assert layer['child_component_parents'] == parents
        assert layer['component_costs'] == costs
        assert layer['component_distances'] == distances
        assert layer['supported_path_bound'] == bound
        summaries.append([layer['width'], bound])
        child = layer, distances
    return summaries[-1][1], summaries[::-1]


def short_inputs(batch):
    base = batch['base']
    assert len(batch['small_inputs']) == batch['arbitrary_input_minimum_width']
    originals = classes = 0
    for width, row in enumerate(batch['small_inputs']):
        assert row['width'] == width
        quotient = {}
        for initial in range(base**width):
            word = digits(initial, width, base)
            key = tuple(word[i]+word[-1-i] for i in range(width//2))
            key += (2*base+word[width//2] if width % 2 else 2*base-1,)
            path = [[initial, width]]
            while True:
                first, overflow = add_columns(word, word[::-1], 1, base)
                if overflow:
                    break
                following, overflow = add_columns(first, first[::-1], 0, base)
                word = following+[overflow]
                path.append([value_of(word, base), len(word)])
                assert len(path)-1 <= batch['coarse_all_width_step_bound']
            steps = len(path)-1
            if key in quotient:
                assert quotient[key] == steps
            quotient[key] = steps
            if initial == row['witness'][0]:
                assert row['witness'] == [initial, width]
                assert path == row['witness_trace']
                assert steps == row['maximum_successful_steps']
            originals += 1
        histogram = Counter(quotient.values())
        assert row['radial_classes'] == len(quotient) == (2*base-1)**(width//2)*(base if width % 2 else 1)
        assert row['exit_time_histogram'] == {str(k): v for k, v in sorted(histogram.items())}
        assert row['maximum_successful_steps'] == max(quotient.values())
        assert 0 <= row['witness'][0] < base**width
        classes += len(quotient)
    return {'original_inputs': originals, 'radial_classes': classes,
            'maximum_successful_steps': max(row['maximum_successful_steps'] for row in batch['small_inputs'])}


def verify_batch(batch, check_short=True):
    base = batch['base']
    assert base in (3, 4, 5, 6, 7, 8, 10, 14, 26)
    assert batch['maximum_radius'] == 16 and batch['candidate_cap'] == 1000
    previous, parent_edges = [(0, 0)], {((0, 0), (0, 0))}
    counts = []
    for radius, layer in enumerate(batch['layers'], 1):
        assert radius == layer['width']
        modulus = base**(radius-1)
        lifted = [(low+a*modulus, high*base+z) for low, high in previous
                  for a in range(base) for z in range(base)]
        expected = sorted(state for state in lifted if image_prefix(state, radius, base))
        states = [tuple(state) for state in layer['states']]
        assert states == expected and len(states) <= 1000
        assert layer['raw_lift_count'] == len(lifted)
        index = {state: i for i, state in enumerate(states)}
        expected_edges = set()
        for i, source in enumerate(states):
            for target in boundary_targets(source, radius, base):
                if target in index and ((source[0] % modulus, source[1]//base),
                                        (target[0] % modulus, target[1]//base)) in parent_edges:
                    expected_edges.add((i, index[target]))
        edges = [tuple(edge) for edge in layer['edges']]
        assert edges == sorted(expected_edges)
        _, internal, _ = check_components(states, edges, layer)
        previous = [states[i] for i in layer['retained_indices']]
        parent_edges = {(states[a], states[b]) for a, b in internal}
        counts.append([radius, len(states), len(edges), len(previous)])
        if not previous:
            assert radius == len(batch['layers'])
    summary = {'base': base, 'status': batch['status'], 'graph_counts': counts}
    if previous:
        assert base not in (3, 5) and batch['status'] == 'candidate_cap_incomplete'
        radius = len(batch['layers'])+1
        assert radius <= 16
        modulus = base**(radius-1)
        admitted = sum(image_prefix((low+a*modulus, high*base+z), radius, base)
                       for low, high in previous for a in range(base) for z in range(base))
        assert admitted > 1000
        assert batch['frontier'] == {'radius': radius, 'raw_lifts': len(previous)*base*base,
                                     'admitted_candidates': admitted}
        assert not any('bound' in key or 'minimum_width' in key or key == 'small_inputs' for key in batch)
        summary['frontier'] = batch['frontier']
        return summary
    assert base in (3, 5) and batch['status'] == 'empty_recurrent_core' and batch['frontier'] is None
    radius = len(batch['layers'])
    assert radius == {3: 5, 5: 3}[base]
    bound, by_width = component_bounds(batch['layers'], base)
    assert batch['wide_image_step_bound'] == bound == {3: 16, 5: 13}[base]
    assert batch['wide_image_minimum_width'] == 2*radius+1
    assert batch['arbitrary_input_minimum_width'] == 2*radius
    assert batch['wide_arbitrary_step_bound'] == bound+1
    assert batch['coarse_all_width_step_bound'] == bound+2*radius
    if check_short:
        summary['short_input_controls'] = short_inputs(batch)
    assert batch['all_width_step_bound'] == max(bound+1, max(row['maximum_successful_steps'] for row in batch['small_inputs']))
    summary.update(all_width_step_bound=batch['all_width_step_bound'], component_bounds_by_width=by_width)
    return summary


def validate(data, check_hashes=True):
    assert data['schema'] == 'plateau-boundary-termination-v1'
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 968
    if check_hashes:
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    assert data['all_width_plateau_termination_bases'] == [3, 5]
    for key in ('edge_realizability_asserted', 'ordinary_reverse_add_termination_asserted',
                'base1634_trajectory_extended', 'state_cap_increases'):
        assert data[key] is False
    assert [batch['base'] for batch in data['batches']] == [3, 4, 5, 6, 7, 8, 10, 14, 26]
    summaries = [verify_batch(batch) for batch in data['batches']]
    assert sum(row.get('short_input_controls', {}).get('original_inputs', 0) for row in summaries) == 33430
    return {'status': 'plateau_boundary_termination_independently_verified',
            'preserved_non_overview_bindings': preserved, 'batches': summaries,
            'imports_new_producer_arithmetic': False,
            'all_width_plateau_termination_bases': [3, 5],
            'ordinary_reverse_add_termination_asserted': False}


def main():
    name = 'results/plateau_boundary_termination_certificate.json.gz'
    path = ROOT/name
    report = validate(json.loads(gzip.decompress(path.read_bytes())))
    report.update(certificate=name, certificate_sha256=sha256(path.read_bytes()).hexdigest())
    (ROOT/'results/plateau_boundary_termination_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
