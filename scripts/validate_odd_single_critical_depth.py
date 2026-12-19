"""Rebuild the unbounded inverse-stack obstruction by sum/difference columns."""
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import ceil, floor
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/realization_checkpoint_verification.json'
CHECKPOINT_SHA = '2e2033642ad66f331ac90f3a52cf64696772d9a07ff640628d9373270e5234aa'
CERTIFICATE = 'results/odd_single_critical_depth_certificate.json.gz'
REPORT = 'results/odd_single_critical_depth_validation.json'
BOUND_FILES = {CHECKPOINT,
    'lychrelf/odd_single_critical_depth.py', 'scripts/certify_odd_single_critical_depth.py',
    'scripts/validate_odd_single_critical_depth.py', 'tests/test_odd_single_critical_depth.py',
    'docs/odd-single-critical-depth.md', 'lychrelf/odd_auxiliary_growth.py',
    'lychrelf/auxiliary_stationary_rays.py', 'docs/odd-noncritical-growth.md',
    'docs/odd-interval-pulses.md', 'docs/odd-late-critical.md',
    'results/odd_noncritical_growth_certificate.json.gz',
    'results/odd_noncritical_growth_validation.json',
    'results/odd_interval_pulses_certificate.json.gz',
    'results/odd_interval_pulses_validation.json',
    'results/odd_late_critical_certificate.json.gz', 'results/odd_late_critical_validation.json',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py'}


def plus(x, y):
    return (x[0]+y[0], x[1]+y[1])


def times(x, a):
    return (x[0]*a, x[1]*a)


def minus(x, y):
    return plus(x, times(y, -1))


def intersect(interval, inequalities):
    lower, upper = interval
    for slope, intercept in inequalities:
        if slope == 0:
            if intercept < 0:
                return None
        elif slope > 0:
            lower = max(lower, ceil(Fraction(-intercept, slope)))
        else:
            limit = floor(Fraction(-intercept, slope))
            upper = limit if upper is None else min(upper, limit)
    return None if upper is not None and upper < lower else (lower, upper)


def union_intervals(intervals):
    result = []
    for lo, hi in sorted(intervals):
        if not result or result[-1][1] is not None and lo > result[-1][1]+1:
            result.append((lo, hi))
        elif result[-1][1] is not None:
            result[-1] = (result[-1][0], None if hi is None else max(result[-1][1], hi))
    return result


def raw_columns(base, state, y, interval):
    a, d, e, f, pending = state
    top = plus(base, (0, -1))
    for E, F, A, D in product((0, 1), repeat=4):
        # Determine the first digits from their sum and their difference.
        total = plus(minus(y, pending), plus((0, -e), times(base, E)))
        difference = plus((0, a-D), times(base, d-A))
        u = times(plus(total, difference), Fraction(1, 2))
        v = times(minus(total, difference), Fraction(1, 2))
        assert u[0].denominator == v[0].denominator == 1
        if u[1].denominator != 1 or v[1].denominator != 1:
            continue
        u, v = tuple(map(int, u)), tuple(map(int, v))
        x = plus(u, plus((0, -a), times(base, A)))
        low = minus(y, pending)
        following = plus(total, plus((0, F), times(base, -f)))
        inequalities = [x, minus(times(top, 2), x)]
        for digit in (u, v, pending, low, following):
            inequalities.extend((digit, minus(top, digit)))
        allowed = intersect(interval, inequalities)
        if allowed is not None:
            yield x, (A, D, E, F, following), allowed


def local_graph(residue, depth, length):
    m, base = (64, residue), (128, 2*residue+1)
    domain = (ceil(Fraction(25-residue, 64)), None)
    first = [(1, 1), (1, 0), (0, 0), (0, 0), (0, 1), (1, 0), (0, 1), (1, 0)]
    pending = (112, (7*residue+3)//4)
    references = [pending]
    for (c, d), (_, D) in zip(first, first[1:]):
        pending = plus(minus(times(base, 1+d), times(pending, 2)), (0, -1+c-2*D))
        references.append(plus(pending, (0, D-d)))
    height = [0, int(length == 2), -1, 0, 0, 0, 0, 0]
    graph = {}
    for flags in product((0, 1), repeat=depth+1):
        stack = tuple((1, 1, flags[-1] if row == depth-1 else 0, flags[row],
                       plus(references[0], (0, flags[row]-(flags[-1] if row == depth-1 else 0))))
                      for row in range(depth))
        graph[stack] = [domain]
    layers = [graph]
    for j in range(7):
        y = plus(plus(references[j], references[j+1]), times(m, height[j]+height[j+1]))
        following = {}
        for stack, intervals in graph.items():
            for interval in intervals:
                partial = [((), y, interval)]
                for state in stack:
                    partial = [(prefix+(target,), x, valid)
                               for prefix, output, allowed in partial
                               for x, target, valid in raw_columns(base, state, output, allowed)]
                for target, _, valid in partial:
                    following.setdefault(target, []).append(valid)
        graph = {state: union_intervals(domains) for state, domains in following.items()}
        layers.append(graph)
    return domain, references, height, layers


def verify_case(record, residue, depth, length):
    assert (record['residue'], record['depth'], record['interval_length']) == (residue, depth, length)
    domain, reference, heights, layers = local_graph(residue, depth, length)
    canonical = [[{'stack': stack, 'domains': domains} for stack, domains in sorted(layer.items())]
                 for layer in layers]
    canonical = json.loads(json.dumps(canonical))
    assert record['parameter_domain'] == list(domain)
    assert record['reference_normalized'] == [list(x) for x in reference]
    assert record['heights'] == heights and record['layers'] == canonical
    counts = [sum(map(len, layer.values())) for layer in layers]
    assert counts == ([8, 16, 20, 20, 16, 28, 24, 0] if depth == 2 else
                      [16, 64, 24, 56, 64, 32, 32, 0])
    assert record['state_domain_counts'] == counts and not layers[-1]
    return sum(counts)


def independent_root(base):
    m = base//2
    current, states, word = (0, 0, 1), [], []
    while current not in states:
        states.append(current)
        c, d, k = current
        possibilities = []
        for D in (0, 1):
            kk = base*(1+d)-2*k-1+c-2*D
            bounds = {(0, 0): (0, m), (0, 1): (m, 2*m-2),
                      (1, 0): (2, m), (1, 1): (m, 2*m)}
            lo, hi = bounds[d, D]
            if lo <= kk <= hi:
                possibilities.append((D, kk))
        assert len(possibilities) == 1
        D, kk = possibilities[0]
        word.append(base*(1+d)-k-1-D)
        current = (d, D, kk)
    assert current == states[0]
    return states, word


@lru_cache(None)
def integer_columns(base, state, output):
    a, d, e, f, p = state
    result = []
    for E, F, A, D in product((0, 1), repeat=4):
        total, difference = output-p-e+base*E, a-D+base*(d-A)
        if (total+difference) % 2:
            continue
        u, v = (total+difference)//2, (total-difference)//2
        x, low, pending = u-a+base*A, output-p, total+F-base*f
        if 0 <= x <= 2*base-2 and all(0 <= digit < base for digit in (u, v, low, p, pending)):
            result.append((x, (A, D, E, F, pending)))
    return result


def verify_control(record):
    base, i = record['base'], record['critical_phase']
    refs, stationary = independent_root(base)
    m = base//2
    assert [j for j, (c, d, k) in enumerate(refs) if c == d and k == m] == [i]
    assert record['pair_count'] == len(refs) and (base+5) % 8 == 4
    assert record['critical_class'] == ('A' if refs[i][0] == 0 else 'D')
    assert len(record['cases']) == 2
    for case, (depth, length) in zip(record['cases'], ((2, 2), (3, 1))):
        assert (case['depth'], case['interval_length']) == (depth, length)
        height = [0]*(len(refs)+1)
        for j in range(i-length+1, i+1):
            height[j] = (2*refs[i][0]-1)*(-1)**(i-j)
        states = set(product(((0, 0, 1, 0, 0), (0, 0, 1, 1, 1)), repeat=depth))
        counts = [len(states)]
        for j, s in enumerate(stationary):
            following = set()
            for stack in states:
                paths = [((), s+m*(height[j]+height[j+1]))]
                for state in stack:
                    paths = [(prefix+(q,), x) for prefix, y in paths
                             for x, q in integer_columns(base, state, y)]
                following.update(q for q, _ in paths)
            states = following
            counts.append(len(states))
            if not states:
                break
        assert case['layer_counts'] == counts and len(counts)-1 == i+5 and counts[-1] == 0
        integer_columns.cache_clear()
    return sum(len(case['layer_counts'])-1 for case in record['cases'])


def verify_data(data):
    assert data['schema'] == 'odd-single-critical-depth-v1'
    assert data['base_scope'] == 'stationary-positive odd b>=51 with q=1 and v2(b+5)=2'
    assert data['parameter_scope'] == 'm=64*t+r, r=3,7,...,63, integer t with m>=25'
    assert data['fourth_avoiding_prefix_language_empty'] is True
    assert data['entry_time_bound_conditional_on_entry'] == 3 and data['initial_width_scope'] == 'n>=2*L'
    for flag in ('all_trajectories_enter_S_asserted', 'arbitrary_Q_termination_asserted',
                 'ordinary_lychrel_existence_asserted', 'two_critical_sites_asserted', 'other_valuations_asserted'):
        assert data[flag] is False
    expected = [(r, d, ell) for d, ell in ((2, 2), (3, 1)) for r in range(3, 64, 4)]
    assert len(data['symbolic_cases']) == len(expected)
    domains = sum(verify_case(row, *args) for row, args in zip(data['symbolic_cases'], expected))
    assert [r['base'] for r in data['whole_root_controls']] == [447, 735, 767, 1007, 1047, 1511, 1535, 1671, 1695, 1911, 3071, 49151]
    columns = sum(verify_control(row) for row in data['whole_root_controls'])
    failed = data['broader_valuation_local_survivor']
    assert (failed['base'], failed['valuation'], failed['interval_length']) == (51, 3, 1)
    assert failed['root_reachability_asserted'] is False and failed['phases'] == list(range(-3, 6))
    reference, height = [2,45,12,25,0,49,4,40,22], [0,0,0,-1,0,0,0,0,0]
    word = [reference[j]+reference[j+1]+25*(height[j]+height[j+1]) for j in range(8)]
    assert failed['output_word'] == word and len(failed['stack_path']) == 9
    assert failed['stack_path'][0] == [[0,0,1,1,2],[0,0,1,1,2],[0,0,0,0,2]]
    for y, source, target in zip(word, failed['stack_path'], failed['stack_path'][1:]):
        assert len(source) == len(target) == 3
        for q, qq in zip(source, target):
            choices = [x for x, result in integer_columns(51, tuple(q), y) if result == tuple(qq)]
            assert len(choices) == 1
            y = choices[0]
    integer_columns.cache_clear()
    return {'unbounded_symbolic_cases': 32, 'symbolic_state_domains': domains,
            'whole_root_control_bases': 12, 'whole_root_stack_columns': columns,
            'broader_valuation_surviving_raw_columns': 24,
            'imports_new_producer_arithmetic': False, 'parameter_upper_bound': None}


def main():
    raw = (ROOT/CERTIFICATE).read_bytes()
    data = json.loads(gzip.decompress(raw))
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == data['preserved_non_overview_bindings'] == 3480
    assert set(data['source_hashes']) == BOUND_FILES
    for name, digest in data['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    for package in ('odd_noncritical_growth', 'odd_interval_pulses', 'odd_late_critical'):
        validation = json.loads((ROOT/('results/'+package+'_validation.json')).read_text())
        assert validation['certificate_sha256'] == sha256((ROOT/('results/'+package+'_certificate.json.gz')).read_bytes()).hexdigest()
    metrics = verify_data(data)
    report = {'status': 'odd_single_critical_depth_independently_verified',
              'certificate': CERTIFICATE, 'certificate_sha256': sha256(raw).hexdigest(),
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': 3480, **metrics,
              **{key: data[key] for key in ('base_scope', 'fourth_avoiding_prefix_language_empty',
                  'entry_time_bound_conditional_on_entry', 'initial_width_scope',
                  'all_trajectories_enter_S_asserted', 'arbitrary_Q_termination_asserted',
                  'ordinary_lychrel_existence_asserted', 'two_critical_sites_asserted', 'other_valuations_asserted')}}
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
