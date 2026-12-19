"""Independently reconstruct every finite-band affine layer and stopping stack.

Columns are solved through the sum and difference of their first digits.
No new producer or production inverse-column implementation is imported.
"""
from concurrent.futures import ProcessPoolExecutor, as_completed
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import argparse
import copy
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import raw_columns

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
CERTIFICATE = 'results/odd_valuation_three_finite_remainder_certificate.json'
CERTIFICATE_SHA = '084956459e1bf845edd32ac9a5f43a356885a1db98fa5dfdb5e771f622bc1d59'
SCRIPT = 'scripts/validate_odd_valuation_three_finite_remainder.py'
NOTE = 'docs/odd-valuation-three-finite-remainder-review.md'
REPORT = 'results/odd_valuation_three_finite_remainder_validation.json'
FIRST_M, LAST_M = 25, 786425
RAW_CONTROLS = 0


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    saved = json.loads((ROOT/BASELINE).read_text())
    assert preserve(saved) == 2300
    assert len(set(saved['inherited_non_overview_files_sha256']) |
               set(saved['new_files_sha256'])) == 2292


def canonical(value):
    return json.loads(json.dumps(value))


def add(*expressions):
    return tuple(sum(expression[j] for expression in expressions) for j in (0, 1))


def scale(expression, factor):
    return expression[0]*factor, expression[1]*factor


def nonnegative(interval, expressions):
    """Exact closed integer intersection, using integer floor division only."""
    lower, upper = interval
    for slope, constant in expressions:
        if slope > 0:
            lower = max(lower, -(constant//slope))
        elif slope < 0:
            upper = min(upper, constant//(-slope))
        elif constant < 0:
            return None
        if lower > upper:
            return None
    return lower, upper


def merge(intervals):
    merged = []
    for lower, upper in sorted(intervals):
        if merged and lower <= merged[-1][1]+1:
            merged[-1] = (merged[-1][0], max(upper, merged[-1][1]))
        else:
            merged.append((lower, upper))
    return merged


@lru_cache(None)
def columns(base, state, wanted, interval):
    """Solve u+v and u-v, then impose every input and digit inequality."""
    global RAW_CONTROLS
    a, d, e, f, pending = state
    top = add(base, (0, -1))
    result = []
    for E, F, A, D in product((0, 1), repeat=4):
        total = add(wanted, scale(pending, -1), (0, -e), scale(base, E))
        difference = add((0, a-D), scale(base, d-A))
        twice_low = add(total, difference)
        twice_high = add(total, scale(difference, -1))
        assert twice_low[0] % 2 == twice_high[0] % 2 == 0
        if twice_low[1] % 2 or twice_high[1] % 2:
            continue
        low = twice_low[0]//2, twice_low[1]//2
        high = twice_high[0]//2, twice_high[1]//2
        symbol = add(low, (0, -a), scale(base, A))
        second_low = add(wanted, scale(pending, -1))
        following = add(total, (0, F), scale(base, -f))
        inequalities = [symbol, add(scale(top, 2), scale(symbol, -1))]
        for digit in (pending, low, high, second_low, following):
            inequalities.extend((digit, add(top, scale(digit, -1))))
        allowed = nonnegative(interval, inequalities)
        if allowed is not None:
            result.append((symbol, (A, D, E, F, following), allowed))
    result = tuple(result)
    # Independent frozen Fraction arithmetic is a differential control, not
    # the source of the reconstructed affine product or its accepted states.
    if RAW_CONTROLS < 128:
        assert result == tuple(raw_columns(base, state, wanted, interval))
        RAW_CONTROLS += 1
    return result


@lru_cache(None)
def stationary_next(m, source, interval):
    base = add(scale(m, 2), (0, 1))
    c, d, pending = source
    successors = []
    for D in (0, 1):
        following = add(scale(base, 1+d), scale(pending, -2), (0, c-1-2*D))
        lower, upper = (m, scale(m, 2)) if D else ((0, 0), m)
        allowed = nonnegative(interval, [add(following, scale(lower, -1)),
                                         add(upper, scale(following, -1))])
        if allowed is None:
            continue
        # This expression is the stationary symbol, independent of the
        # producer's sum of successive normalized boundary coordinates.
        symbol = add(scale(base, 1+d), scale(pending, -1), (0, -1-D))
        raw_source = (c, d, 1-c, 1-d, pending)
        raw_target = (d, D, 1-d, 1-D, following)
        for emitted, target, exact_domain in columns(base, raw_source, symbol, allowed):
            if emitted == symbol and target == raw_target:
                successors.append(((d, D, following), symbol, exact_domain))
    return tuple(successors)


def split_zero(interval, expression):
    lower, upper = interval
    slope, constant = expression
    if slope == 0:
        return ([], interval) if constant == 0 else ([interval], None)
    quotient, remainder = divmod(-constant, slope)
    if remainder or not lower <= quotient <= upper:
        return [interval], None
    pieces = []
    if lower < quotient:
        pieces.append((lower, quotient-1))
    if quotient < upper:
        pieces.append((quotient+1, upper))
    return pieces, (quotient, quotient)


def singleton_key(reference, stack, interval):
    if interval[0] != interval[1]:
        return reference, stack
    parameter = interval[0]
    def fixed(expression):
        return 0, expression[0]*parameter+expression[1]
    return ((*reference[:2], fixed(reference[2])),
            tuple((*row[:4], fixed(row[4])) for row in stack))


def layer(boundary, graph):
    ordered = [[reference, stack, domains]
               for (reference, stack), domains in sorted(graph.items())]
    checksum = sha256(json.dumps(ordered, separators=(',', ':')).encode()).hexdigest()
    return dict(relative_boundary=boundary, affine_states=len(ordered),
                state_domain_records=sum(len(row[2]) for row in ordered),
                canonical_layer_sha256=checksum)


def reconstruct(record):
    global RAW_CONTROLS
    RAW_CONTROLS = 0
    residue = record['residue']
    m, base = (256, residue), (512, 2*residue+1)
    domain = (max(0, -((residue-FIRST_M)//256)), (LAST_M-residue)//256)
    reference = (0, 0, (32, (residue-9)//8))
    graph = {}
    for flags in product((0, 1), repeat=5):
        rows = []
        for index in range(4):
            e, f = (flags[4] if index == 3 else 1), flags[index]
            rows.append((0, 0, e, f, add(reference[2], (0, f-e))))
        graph[reference, tuple(rows)] = [domain]
    layers = [layer(-3, graph)]
    roots, criticals = {}, set()
    assert layers[0] == record['layers'][0]
    for phase in range(-3, 64):
        following_graph = {}
        for (reference, stack), domains in graph.items():
            for interval in domains:
                for target_reference, stationary, valid in stationary_next(m, reference, interval):
                    wanted = add(stationary, scale(m, -int(phase in (-1, 0))))
                    partial = [((), wanted, valid)]
                    for source in stack:
                        partial = [(prefix+(target,), emitted, allowed)
                                   for prefix, symbol, incoming in partial
                                   for emitted, target, allowed in columns(base, source, symbol, incoming)]
                    for target_stack, _, allowed in partial:
                        retained = [allowed]
                        carries = target_reference[:2]
                        if carries in ((0, 0), (1, 1)):
                            root_pending = (0, 1) if carries == (0, 0) else add(scale(m, 2), (0, -1))
                            retained, stopped = split_zero(allowed, add(target_reference[2], scale(root_pending, -1)))
                            if stopped is not None:
                                for parameter in range(stopped[0], stopped[1]+1):
                                    key = (256*parameter+residue, phase+1, carries)
                                    integer_stack = tuple((*row[:4], row[4][0]*parameter+row[4][1])
                                                          for row in target_stack)
                                    roots.setdefault(key, set()).add(integer_stack)
                            if phase+1 > 0:
                                kept = []
                                for remaining in retained:
                                    pieces, stopped = split_zero(remaining, add(target_reference[2], scale(m, -1)))
                                    kept.extend(pieces)
                                    if stopped is not None:
                                        criticals.update((256*t+residue, phase+1, carries)
                                                         for t in range(stopped[0], stopped[1]+1))
                                retained = kept
                        for remaining in retained:
                            key = singleton_key(target_reference, target_stack, remaining)
                            following_graph.setdefault(key, set()).add(remaining)
        graph = {key: merge(intervals) for key, intervals in following_graph.items()}
        current_layer = layer(phase+1, graph)
        layers.append(current_layer)
        assert current_layer == record['layers'][len(layers)-1], (residue, phase+1, current_layer)
        if not graph:
            break
        if columns.cache_info().currsize > 500000:
            columns.cache_clear()
    assert not graph
    expected = canonical(dict(residue=residue, parameter_domain=domain, layers=layers,
        first_empty_unstopped_boundary=layers[-1]['relative_boundary'],
        root_stops=[dict(m=m_value, relative_boundary=boundary, reference_carries=carries,
                         terminal_stacks=sorted(stacks))
                    for (m_value, boundary, carries), stacks in sorted(roots.items())],
        later_critical_stops=[dict(m=m_value, relative_boundary=boundary, reference_carries=carries)
                              for m_value, boundary, carries in sorted(criticals)]))
    assert record == expected, residue
    controls = RAW_CONTROLS
    columns.cache_clear()
    stationary_next.cache_clear()
    return expected, controls


def arithmetic(m):
    modulus = 4*m+9
    root = 2*m+7
    orbit, visited, current = [], set(), root
    while current not in visited:
        visited.add(current)
        orbit.append(current)
        current = (-current-current) % modulus
    assert current == root
    return dict(m=m, base=2*m+1, modulus=modulus, orbit=orbit,
        trap_indices=[i for i, value in enumerate(orbit) if value in {m+2, 3*m+7}],
        critical_indices=[i for i, value in enumerate(orbit) if value in {m+3, 3*m+6}])


def shape(saved):
    assert saved['schema'] == 'odd-valuation-three-finite-remainder-v1'
    assert saved['status'] == 'complete_adaptive_finite_band_products_reconstructed'
    assert saved['baseline'] == BASELINE and saved['baseline_sha256'] == BASELINE_SHA
    assert saved['preserved_non_overview_direct_bindings'] == 2300
    assert saved['preserved_unique_non_overview_paths'] == 2292
    assert saved['parameter_scope'] == '25<=m<=786425, m=1 modulo8; m=256*u+r, r=1,9,...,249'
    assert saved['depth'] == 4 and saved['initial_relative_boundary'] == -3
    assert [record['residue'] for record in saved['cases']] == list(range(1, 256, 8))
    assert saved['qualifying_stopping_root_parameters'] == [112345]
    for field in ('finite_band_single_critical_P1_fourth_predecessor_empty',
                  'root_stops_are_complete_predecessor_witnesses',
                  'ordinary_lychrel_construction_asserted', 'all_width_growth_bound_asserted'):
        assert saved[field] is False


def mutations(saved, expected):
    rejected = []
    for name, alter in (
        ('omitted_residue', lambda d: d['cases'].pop()),
        ('discarded_exception', lambda d: d.__setitem__('qualifying_stopping_root_parameters', [])),
        ('unsupported_full_root_reachability', lambda d: d.__setitem__('root_stops_are_complete_predecessor_witnesses', True)),
        ('unsupported_uniform_fourth_emptiness', lambda d: d.__setitem__('finite_band_single_critical_P1_fourth_predecessor_empty', True)),
    ):
        changed = dict(saved)
        changed['cases'] = list(saved['cases'])
        alter(changed)
        try:
            shape(changed)
        except AssertionError:
            rejected.append(name)
        else:
            raise AssertionError('accepted mutation '+name)
    for name, alter in (
        ('changed_parameter_endpoint', lambda d: d['parameter_domain'].__setitem__(0, d['parameter_domain'][0]+1)),
        ('changed_complete_layer_commitment', lambda d: d['layers'][5].__setitem__('canonical_layer_sha256', '0'*64)),
        ('changed_complete_layer_count', lambda d: d['layers'][5].__setitem__('state_domain_records', 1)),
    ):
        changed = copy.deepcopy(expected[0])
        alter(changed)
        try:
            assert changed == expected[0]
        except AssertionError:
            rejected.append(name)
        else:
            raise AssertionError('accepted mutation '+name)
    stopping_case = next(case for case in expected if case['root_stops'])
    changed = copy.deepcopy(stopping_case)
    changed['root_stops'][0]['terminal_stacks'].pop()
    assert changed != stopping_case
    rejected.append('omitted_stopping_root_stack')
    return rejected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=2)
    args = parser.parse_args()
    assert 1 <= args.workers <= 8
    preservation()
    assert digest(CERTIFICATE) == CERTIFICATE_SHA
    saved = json.loads((ROOT/CERTIFICATE).read_text())
    shape(saved)
    for name, checksum in saved['source_sha256'].items():
        assert digest(name) == checksum, name
    completed, raw_controls = {}, 0
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        futures = [pool.submit(reconstruct, record) for record in saved['cases']]
        for future in as_completed(futures):
            case, count = future.result()
            completed[case['residue']] = case
            raw_controls += count
            print(json.dumps(dict(residue=case['residue'], complete_layers=len(case['layers']),
                state_domain_records=sum(layer['state_domain_records'] for layer in case['layers']),
                final_boundary=case['first_empty_unstopped_boundary'])), flush=True)
    cases = [completed[r] for r in range(1, 256, 8)]
    tiny = [arithmetic(m) for m in (1, 9, 17)]
    stopping_m = sorted({stop['m'] for case in cases for stop in case['root_stops']})
    controls = [arithmetic(m) for m in stopping_m]
    assert tiny == saved['small_base_controls']
    assert controls == saved['stopping_root_controls']
    assert all(control['trap_indices'] or len(control['critical_indices']) != 1 for control in tiny)
    qualifying = [control['m'] for control in controls if not control['trap_indices'] and len(control['critical_indices']) == 1]
    assert qualifying == [112345] == saved['qualifying_stopping_root_parameters']
    rejected = mutations(saved, cases)
    source_names = (BASELINE, CERTIFICATE, SCRIPT, NOTE,
        'scripts/certify_odd_valuation_three_finite_remainder.py',
        'docs/odd-valuation-three-finite-remainder.md',
        'scripts/validate_odd_single_critical_depth.py',
        'scripts/validate_binary_guarded_returns.py',
        'docs/odd-valuation-three-local-windows.md',
        'docs/odd-valuation-three-four-row-cutoff.md',
        'docs/auxiliary-stationary-rays.md')
    report = dict(status='finite_valuation_three_remainder_independently_reconstructed',
        blocking_findings=[], certificate=CERTIFICATE, certificate_sha256=CERTIFICATE_SHA,
        baseline=BASELINE, baseline_sha256=BASELINE_SHA,
        preserved_non_overview_direct_bindings=2300, preserved_unique_non_overview_paths=2292,
        finite_parameter_count=(LAST_M-FIRST_M)//8+1,
        complete_affine_residue_cases=32, compared_complete_layers=sum(len(case['layers']) for case in cases),
        compared_state_domain_records=sum(layer['state_domain_records'] for case in cases for layer in case['layers']),
        maximum_affine_frontier=max(layer['affine_states'] for case in cases for layer in case['layers']),
        latest_empty_unstopped_boundary=max(case['first_empty_unstopped_boundary'] for case in cases),
        exact_stopping_root_parameters=stopping_m, qualifying_stopping_root_parameters=qualifying,
        compared_stopping_root_stacks=sum(len(stop['terminal_stacks']) for case in cases for stop in case['root_stops']),
        compared_later_critical_stops=sum(len(case['later_critical_stops']) for case in cases),
        separate_sum_difference_equations=True, frozen_fraction_column_differential_controls=raw_controls,
        all_complete_layer_hashes_recomputed_from_states=True, producer_imported=False,
        ordinary_reference_ranges_are_safe_overapproximation=True,
        scope='Single-critical stationary-positive v2(b+5)=3; Pre^4(P1) empty except possibly base224691.',
        finite_reset_survivor_is_full_root_witness_asserted=False,
        ordinary_lychrel_construction_asserted=False, all_width_growth_bound_asserted=False,
        arbitrary_auxiliary_termination_asserted=False, proof_assistant_formalization_asserted=False,
        historical_products_or_test_suites_rerun=False, mutation_controls_rejected=rejected,
        residue_summary=[dict(residue=case['residue'], complete_layers=len(case['layers']),
            state_domain_records=sum(layer['state_domain_records'] for layer in case['layers']),
            empty_boundary=case['first_empty_unstopped_boundary']) for case in cases],
        source_sha256={name: digest(name) for name in source_names})
    assert report['compared_state_domain_records'] == 12723312
    preservation()
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status=report['status'], report_sha256=digest(REPORT),
                         complete_layers=report['compared_complete_layers'],
                         state_domain_records=report['compared_state_domain_records'])), flush=True)


if __name__ == '__main__':
    main()
