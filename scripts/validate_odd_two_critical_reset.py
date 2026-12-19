"""Independent sum/difference verification of enlarged critical windows."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import ceil
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import (
    independent_root, integer_columns, minus, plus, raw_columns, times, union_intervals,
)

CHECKPOINT = 'results/threshold_checkpoint_verification.json'
CHECKPOINT_SHA = '333022587057aa022c5bda66d4a7a4e6668c5b26d3651663d0ae5a085c385dda'
CERTIFICATE = 'results/odd_two_critical_reset_certificate.json.gz'
REPORT = 'results/odd_two_critical_reset_validation.json'
CONTROL_BASES = [887, 1455, 1983, 2295, 2447, 2703, 2823, 3327,
                 3495, 4191, 4247, 4727, 4911, 5463, 5847, 5927,
                 6015, 7743, 10047]
BOUND_FILES = {CHECKPOINT,
    'lychrelf/odd_two_critical_reset.py', 'scripts/certify_odd_two_critical_reset.py',
    'scripts/validate_odd_two_critical_reset.py', 'tests/test_odd_two_critical_reset.py',
    'docs/odd-two-critical-reset.md',
    'lychrelf/odd_single_critical_depth.py', 'scripts/validate_odd_single_critical_depth.py',
    'lychrelf/odd_auxiliary_growth.py', 'lychrelf/auxiliary_stationary_rays.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
    'docs/odd-single-critical-depth.md', 'docs/odd-two-critical-reset-observations.md',
    'docs/odd-interval-pulses.md', 'docs/odd-live-preimage-strips.md',
    'docs/odd-repeated-preimage-strips.md', 'docs/odd-stationary-preimages.md',
    'results/odd_single_critical_depth_certificate.json.gz',
    'results/odd_interval_pulses_certificate.json.gz',
    'results/odd_live_preimage_strips_certificate.json.gz',
    'results/odd_repeated_preimage_strips_certificate.json.gz',
    'results/odd_stationary_preimages_certificate.json.gz'}


def local_graph(residue, depth, length):
    m, base = (64, residue), (128, 2*residue+1)
    domain = (ceil(Fraction(25-residue, 64)), None)
    first = [(1, 1), (1, 0), (0, 0), (0, 0), (0, 1), (1, 0), (0, 1), (1, 0)]
    pending = (112, (7*residue+3)//4)
    references = [pending]
    for (c, d), (_, D) in zip(first, first[1:]):
        pending = plus(minus(times(base, 1+d), times(pending, 2)), (0, -1+c-2*D))
        references.append(plus(pending, (0, D-d)))
    heights = [0, int(length == 2), -1, 0, 0, 0, 0, 0]
    rows = [(a, d, e, f, plus(references[0], (0, f-e)))
            for a, d, e, f in product((0, 1), repeat=4)]
    graph = {stack: [domain] for stack in product(rows, repeat=depth)}
    layers = [graph]
    for j in range(7):
        output = plus(plus(references[j], references[j+1]), times(m, heights[j]+heights[j+1]))
        following = {}
        for stack, intervals in graph.items():
            for interval in intervals:
                paths = [((), output, interval)]
                for row in stack:
                    paths = [(prefix+(target,), x, valid)
                             for prefix, y, allowed in paths
                             for x, target, valid in raw_columns(base, row, y, allowed)]
                for target, _, valid in paths:
                    following.setdefault(target, []).append(valid)
        graph = {state: union_intervals(domains) for state, domains in following.items()}
        layers.append(graph)
    return domain, references, heights, layers


def verify_case(record, residue, depth, length):
    assert (record['residue'], record['depth'], record['interval_length']) == (residue, depth, length)
    domain, references, heights, layers = local_graph(residue, depth, length)
    canonical = [[{'stack': stack, 'domains': domains} for stack, domains in sorted(g.items())]
                 for g in layers]
    assert record['layers'] == json.loads(json.dumps(canonical))
    assert record['parameter_domain'] == list(domain)
    assert record['reference_normalized'] == [list(r) for r in references]
    assert record['heights'] == heights
    counts = [sum(map(len, layer.values())) for layer in layers]
    assert counts == ([256, 124, 90, 104, 56, 52, 32, 0] if depth == 2 else
                      [4096, 1008, 768, 380, 192, 64, 64, 0])
    assert record['state_domain_counts'] == counts and not layers[-1]
    return sum(counts)


def fingerprint(states):
    return {'count': len(states),
            'sha256': sha256(json.dumps(sorted(states), separators=(',', ':')).encode()).hexdigest()}


def advance(base, states, output):
    result = set()
    for stack in states:
        paths = [((), output)]
        for row in stack:
            paths = [(prefix+(target,), x) for prefix, y in paths
                     for x, target in integer_columns(base, row, y)]
        result.update(target for target, _ in paths)
    return result


def verify_control(record):
    b = record['base']
    refs, stationary = independent_root(b)
    m = b//2
    sites = [j for j, (c, d, k) in enumerate(refs) if c == d and k == m]
    assert len(sites) == 2 and (b+5) % 8 == 4
    assert record['pair_count'] == len(refs) and record['critical_phases'] == sites
    stop = sites[1]-2
    assert record['boundary_phase'] == stop
    states = set(product(((0, 0, 1, 0, 0), (0, 0, 1, 1, 1)), repeat=3))
    prefix = [fingerprint(states)]
    for y in stationary[:stop]:
        states = advance(b, states, y)
        prefix.append(fingerprint(states))
    assert record['prefix_layers'] == prefix
    assert record['boundary_states'] == json.loads(json.dumps(sorted(states)))
    normalized = states
    if refs[sites[1]][0]:
        normalized = {tuple(tuple(1-v for v in row[:4])+(2*m-row[4],)
                            for row in stack) for stack in states}
    R = (7*m+3)//4
    expected = {((1, 1, 0, f0, R+f0), (1, 1, 0, f1, R+f1), (a, d, e, f2, R-e+f2))
                for f0, f1, a, d, e, f2 in product((0, 1), repeat=6)}
    assert normalized == expected
    assert len(record['cases']) == 2
    for case, length in zip(record['cases'], (1, 2)):
        assert case['interval_lengths'] == [0, length]
        heights = [0]*(len(refs)+1)
        for j in range(sites[1]-length+1, sites[1]+1):
            heights[j] = (2*refs[sites[1]][0]-1)*(-1)**(sites[1]-j)
        frontier, layers = states, []
        for j in range(stop, sites[1]+5):
            frontier = advance(b, frontier, stationary[j]+m*(heights[j]+heights[j+1]))
            layers.append(fingerprint(frontier))
        assert case['layers'] == layers and not frontier
    integer_columns.cache_clear()
    return {'layers': len(prefix)+14,
            'states': sum(layer['count'] for layer in prefix)
                      +sum(layer['count'] for case in record['cases'] for layer in case['layers'])}


def verify_scope(data):
    assert data['schema'] == 'odd-two-critical-reset-v1'
    assert data['base_scope'] == 'stationary-positive odd b>=51, q=2, v2(b+5)=2'
    assert data['parameter_scope'] == 'm=64*t+r, r=3,7,...,63, integer t with m>=25'
    assert data['uniform_second_site_length_two_exclusion'] is True
    for field in ('uniform_three_row_normalized_reset_asserted',
                  'uniform_fourth_entry_exclusion_asserted',
                  'all_width_growth_bound_asserted', 'ordinary_lychrel_existence_asserted'):
        assert data[field] is False
    assert data['remaining_selection'] == [0, 1]
    assert data['conditional_last_row_reset'] == 'rho_2=R at phase i2-2 in the complemented A model'


def verify_data(data):
    verify_scope(data)
    cases = [(r, d, ell) for d, ell in ((2, 2), (3, 1)) for r in range(3, 64, 4)]
    assert len(data['symbolic_cases']) == len(cases)
    domains = sum(verify_case(row, *args) for row, args in zip(data['symbolic_cases'], cases))
    assert [r['base'] for r in data['whole_root_controls']] == CONTROL_BASES
    controls = [verify_control(row) for row in data['whole_root_controls']]
    return {'unbounded_symbolic_cases': len(cases), 'symbolic_state_domains': domains,
            'parameter_upper_bound': None, 'whole_root_control_bases': len(controls),
            'whole_root_layers': sum(row['layers'] for row in controls),
            'whole_root_state_occurrences': sum(row['states'] for row in controls),
            'normalized_boundary_states_per_base': 64,
            'imports_new_producer_arithmetic': False}


def main():
    raw = (ROOT/CERTIFICATE).read_bytes()
    data = json.loads(gzip.decompress(raw))
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == data['preserved_non_overview_bindings'] == 3606
    assert set(data['source_hashes']) == BOUND_FILES
    for name, digest in data['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    metrics = verify_data(data)
    scope_keys = ('schema', 'base_scope', 'parameter_scope',
                  'uniform_second_site_length_two_exclusion',
                  'uniform_three_row_normalized_reset_asserted',
                  'uniform_fourth_entry_exclusion_asserted',
                  'all_width_growth_bound_asserted', 'ordinary_lychrel_existence_asserted',
                  'remaining_selection', 'conditional_last_row_reset')
    report = {'status': 'odd_two_critical_reset_independently_verified',
              'certificate': CERTIFICATE, 'certificate_sha256': sha256(raw).hexdigest(),
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': 3606, **metrics,
              **{key: data[key] for key in scope_keys}}
    verify_scope(report)
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
