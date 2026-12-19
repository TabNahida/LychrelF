"""Independently rebuild every buffer carry edge and audit complete graph claims."""
from functools import lru_cache
from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_flexible_returns import check_components
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/descent_checkpoint_verification.json'
CHECKPOINT_SHA = '79a395d1cfb589e86dc12e09fe86cec6797fe95d7a2115785c31f82ac5c0c069'
POSITIVE_BASES = [4, 10, 12, 16, 18, 22, 28, 34]


@lru_cache(None)
def independent_edges(base, state, symbol):
    """Solve the four column equations for legal output digits and carry bits."""
    cz, dz, cf, df, pending = state
    answers = set()
    for next_cz, next_dz, next_cf, next_df in product((0, 1), repeat=4):
        zlow = symbol+cz-base*next_cz
        zhigh = symbol+next_dz-base*dz
        flow = zlow+zhigh+cf-base*next_cf
        fhigh = zlow+zhigh+next_df-base*df
        if all(0 <= digit < base for digit in (zlow, zhigh, flow, fhigh)):
            answers.add((flow+pending, (next_cz, next_dz, next_cf, next_df, fhigh)))
    return answers


def reachable(count, starts, edges):
    outgoing = [[] for _ in range(count)]
    for a, z, _ in edges:
        outgoing[a].append(z)
    seen, queue = set(starts), list(starts)
    for source in queue:
        for target in outgoing[source]:
            if target not in seen:
                seen.add(target)
                queue.append(target)
    return seen


def check_fixed(graph):
    base = graph['base']
    states = [tuple(q) for q in graph['states']]
    assert len(set(states)) == len(states)
    assert graph['starts'] == [0, 1]
    assert states[:2] == [(1, 0, 0, c, c) for c in (0, 1)]
    index = {q: i for i, q in enumerate(states)}
    expected = set()
    for source, state in enumerate(states):
        for symbol in range(2*base-1):
            for output, target in independent_edges(base, state, symbol):
                if output == symbol:
                    assert target in index, ('missing reachable state', base, target)
                    expected.add((source, index[target], symbol))
    actual = [tuple(edge) for edge in graph['edges']]
    assert len(actual) == len(set(actual)) and set(actual) == expected
    assert reachable(len(states), [0, 1], actual) == set(range(len(states)))
    check_components(states, [(a, z) for a, z, _ in actual],
                     {**graph, 'retained_indices': graph['cyclic_vertices'],
                      'maximum_component_rank': max(graph['component_ranks'], default=0)})
    return {'base': base, 'states': len(states), 'edges': len(actual),
            'cyclic_vertices': len(graph['cyclic_vertices']),
            'stationary_radial_ray_excluded': not graph['cyclic_vertices']}


def check_buffer(graph):
    base, pattern = graph['base'], graph['pattern']
    assert pattern and all(type(s) is int and 0 <= s <= 2*base-2 for s in pattern)
    assert pattern[0] <= base-2
    states = [(phase, tuple(state)) for phase, state in graph['states']]
    assert len(set(states)) == len(states)
    assert graph['starts'] == [0, 1] and states[:2] == [(0, (1, 0, 0, c, c)) for c in (0, 1)]
    index = {q: i for i, q in enumerate(states)}
    expected = set()
    for source, (phase, state) in enumerate(states):
        for output, target in independent_edges(base, state, pattern[phase]):
            key = (phase+1) % len(pattern), target
            assert key in index
            expected.add((source, index[key], output))
    actual = [tuple(edge) for edge in graph['edges']]
    assert len(actual) == len(set(actual)) and set(actual) == expected
    assert reachable(len(states), [0, 1], actual) == set(range(len(states)))
    bad = [i for i, (source, _, output) in enumerate(actual) if output != pattern[states[source][0]]]
    assert bad == graph['incorrect_output_edges']
    assert all(not any(a == actual[i][1] for a, _, _ in actual) for i in bad)
    assert graph['incorrect_outputs_have_no_next_input_edge'] is True
    assert graph['prefix_pairs_lost_per_map'] == 1
    return {'base': base, 'pattern': pattern, 'states': len(states), 'edges': len(actual),
            'incorrect_output_edges': len(bad), 'prefix_pairs_lost_per_map': 1}


def reversal(value, width, base):
    return sum((value//base**i % base)*base**(width-1-i) for i in range(width))


def plateau(value, width, base):
    h = value+reversal(value, width, base)+1
    if h >= base**width:
        return None
    return h+reversal(h, width, base), width+1


def prefix(value, width, base, pairs):
    return [value//base**i % base+value//base**(width-1-i) % base for i in range(pairs)]


def finite_controls(buffers):
    quaternary = []
    for pairs in range(1, 7):
        sums = ([2, 1, 4]*pairs)[:pairs]
        splits = [[(a, s-a) for a in range(4) if 0 <= s-a < 4] for s in sums]
        count = 0
        for choices in product(*splits):
            for center_width in range(3):
                width = 2*pairs+center_width
                exterior = sum(a*4**i+h*4**(width-1-i) for i, (a, h) in enumerate(choices))
                for middle in range(4**center_width):
                    result = plateau(exterior+middle*4**pairs, width, 4)
                    assert result is not None and prefix(*result, 4, pairs-1) == sums[:-1]
                    count += 1
        quaternary.append({'pairs': pairs, 'all_boundary_splits_and_centers': count})
    all_bases, total = [], 0
    for graph in buffers:
        base, pattern = graph['base'], graph['pattern']
        count = 0
        for pairs in range(1, 2*len(pattern)+2):
            sums = [pattern[i % len(pattern)] for i in range(pairs)]
            for center_width in range(3):
                width = 2*pairs+center_width
                exterior = sum(min(s, base-1)*base**i+max(0, s-base+1)*base**(width-1-i)
                               for i, s in enumerate(sums))
                for middle in range(base**center_width):
                    result = plateau(exterior+middle*base**pairs, width, base)
                    assert result is not None and prefix(*result, base, pairs-1) == sums[:-1]
                    count += 1
        # Follow one actual seed for the full guaranteed duration.
        pairs = 3*len(pattern)
        sums = [pattern[i % len(pattern)] for i in range(pairs)]
        width = 2*pairs+1
        value = sum(min(s, base-1)*base**i+max(0, s-base+1)*base**(width-1-i)
                    for i, s in enumerate(sums))
        for step in range(pairs):
            assert prefix(value, width, base, pairs-step) == sums[:pairs-step]
            value, width = plateau(value, width, base)
        all_bases.append({'base': base, 'one_step_controls': count,
                          'seed_width': 2*pairs+1, 'guaranteed_seed_maps_replayed': pairs})
        total += count
    lifetimes = []
    for repetitions in range(1, 9):
        word = '001'*repetitions+'2'+'312'*repetitions
        value, width, steps = int(word, 4), len(word), 0
        while (result := plateau(value, width, 4)) is not None:
            value, width = result
            steps += 1
            assert steps < 1024
        lifetimes.append({'repetitions': repetitions, 'initial_width': len(word),
                          'successful_plateau_maps': steps})
    assert [row['successful_plateau_maps'] for row in lifetimes] == [12, 19, 26, 33, 39, 46, 53, 59]
    return {'quaternary_exhaustive_boundaries': quaternary,
            'quaternary_exhaustive_total': sum(row['all_boundary_splits_and_centers'] for row in quaternary),
            'all_base_controls': all_bases, 'all_base_control_total': total,
            'quaternary_finite_lifetimes': lifetimes,
            'finite_lifetimes_extrapolated_to_all_repetitions': False}


def validate(certificate, controls=True):
    assert certificate['schema'] == 'stationary-plateau-buffers-v1'
    assert [g['base'] for g in certificate['fixed_graphs']] == list(range(3, 37))
    assert [g['base'] for g in certificate['buffer_graphs']] == POSITIVE_BASES
    assert certificate['unbounded_finite_plateau_bases'] == POSITIVE_BASES
    assert certificate['one_fixed_finite_seed_infinite_survival_asserted'] is False
    assert certificate['ordinary_lychrel_existence_asserted'] is False
    fixed = [check_fixed(g) for g in certificate['fixed_graphs']]
    buffers = [check_buffer(g) for g in certificate['buffer_graphs']]
    assert [row['base'] for row in fixed if row['cyclic_vertices']] == POSITIVE_BASES
    return {'fixed_graphs': fixed, 'buffer_graphs': buffers,
            'finite_controls': finite_controls(buffers) if controls else None}


def main():
    path = 'results/stationary_plateau_buffers_certificate.json.gz'
    certificate = json.loads(gzip.decompress((ROOT/path).read_bytes()))
    for source, expected in certificate['source_hashes'].items():
        assert sha256((ROOT/source).read_bytes()).hexdigest() == expected, source
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 1019
    result = validate(certificate)
    report = {'status': 'stationary_plateau_buffers_independently_verified',
              'certificate': path, 'certificate_sha256': sha256((ROOT/path).read_bytes()).hexdigest(),
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': preserved,
              'source_hashes': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in
                                ('scripts/validate_stationary_plateau_buffers.py',
                                 'scripts/validate_binary_flexible_returns.py',
                                 'scripts/validate_binary_guarded_returns.py')},
              **result, 'unbounded_finite_plateau_bases': POSITIVE_BASES,
              'one_fixed_finite_seed_infinite_survival_asserted': False,
              'ordinary_lychrel_existence_asserted': False}
    (ROOT/'results/stationary_plateau_buffers_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k not in ('fixed_graphs', 'buffer_graphs', 'finite_controls', 'source_hashes')}))
    print(json.dumps({'fixed_states': sum(r['states'] for r in result['fixed_graphs']),
                      'fixed_edges': sum(r['edges'] for r in result['fixed_graphs']),
                      'buffer_states': sum(r['states'] for r in result['buffer_graphs']),
                      'buffer_edges': sum(r['edges'] for r in result['buffer_graphs']),
                      'quaternary_controls': result['finite_controls']['quaternary_exhaustive_total'],
                      'all_base_controls': result['finite_controls']['all_base_control_total']}))

if __name__ == '__main__':
    main()
