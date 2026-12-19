"""Reconstruct selected mantissa P1 controls with literal two-row columns.

Do not import the new normalized-tail producer or enumerate complete roots.
The written infinitude and finite-width implications are separate proofs.
"""
from copy import deepcopy
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_odd_repeated_preimage_strips import raw_edges
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/higher_valuation_checkpoint_verification.json'
BASELINE_SHA = '75d9c9640863a8f67698bb08850a07855022e2c99a33ef1bc613dc810dc3a6e7'
NOTE = 'docs/odd-valuation-three-mantissa-extinction.md'
CERTIFICATE = 'results/odd_valuation_three_mantissa_extinction_certificate.json'
REPORT = 'results/odd_valuation_three_mantissa_extinction_validation.json'
SOURCES = (BASELINE, NOTE, CERTIFICATE,
           'scripts/certify_odd_valuation_three_mantissa_extinction.py',
           'scripts/validate_odd_valuation_three_mantissa_extinction.py',
           'scripts/validate_odd_repeated_preimage_strips.py',
           'docs/odd-valuation-three-local-windows.md',
           'results/odd_valuation_three_local_windows_validation.json',
           'docs/odd-valuation-three-memory-window.md',
           'results/odd_valuation_three_memory_window_validation.json',
           'docs/odd-higher-valuation-arithmetic-pulse-obstructions-review.md',
           'docs/odd-higher-valuation-short-entry-review.md',
           'docs/odd-interval-pulses.md', 'docs/odd-interval-centers.md')


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def projected(stacks):
    rows = {(a, d, e, p+e-f) for _, (a, d, e, f, p) in stacks}
    return {'count': len(rows), 'sha256': sha256(
        json.dumps(sorted(rows), separators=(',', ':')).encode()).hexdigest()}


def next_reference(base, state):
    """Check stationary candidates in the raw sum/difference relation."""
    c, d, e, f, k = state
    assert (e, f) == (1-c, 1-d)
    options = []
    for D in (0, 1):
        y = base*(1+d)-k-1-D
        kk = base*(1+d)-2*k-1+c-2*D
        target = (d, D, 1-d, 1-D, kk)
        lo, hi = (0, base//2) if D == 0 else (base//2, base-1)
        if lo <= kk <= hi and (y, target) in raw_edges(base, state, y):
            options.append((y, target))
    assert len(options) == 1
    return options[0]


def independent_control(k, t):
    N = 7**(4*k+1)*17*59
    m, base = (N-9)//4, (N-7)//2
    end = 2*t+6
    ref = (0, 0, 1, 1, m)
    for _ in range(2):
        _, ref = next_reference(base, ref)
    assert ref == (0, 1, 1, 0, 2*m-2)
    stacks = {((0, 0, 1, f, 2*m-2+f),
               (0, 0, e, Fbit, (m-1)//2-e+Fbit))
              for f, e, Fbit in product((0, 1), repeat=3)}
    layers = [{'phase': 2, **projected(stacks)}]
    counts = [len(stacks)]
    row_columns = 0
    for phase in range(2, end):
        y, next_ref = next_reference(base, ref)
        for offset, state in enumerate((ref, next_ref)):
            c, d, _, _, pending = state
            assert 1 <= pending+d-c <= 2*m-1
            coordinate = (pending+(base+3)*c+d-state[3]-base-1) % N
            expected = -3*pow(-2, phase-2+offset, N) % N
            assert coordinate == expected and coordinate != (N+5)//2
        following = set()
        for inner, outer in stacks:
            for x, first in raw_edges(base, inner, y):
                for _, second in raw_edges(base, outer, x):
                    following.add((first, second))
        row_columns += 2
        stacks, ref = following, next_ref
        counts.append(len(stacks))
        layers.append({'phase': phase+1, **projected(stacks)})
        raw_edges.cache_clear()
        if not stacks:
            break
    assert not stacks
    return {'k': k, 't': t, 'layers': layers,
            'exact_first_empty_phase': layers[-1]['phase'],
            'raw_stack_layer_counts': counts, 'raw_row_columns': row_columns,
            'maximum_raw_stack_frontier': max(counts)}


def check_scope(data):
    assert data['schema'] == 'odd-valuation-three-mantissa-extinction-v1'
    assert data['selection_range'] == [0, 1000]
    assert data['all_family_members_claimed_selected'] is False
    assert data['all_valuation_three_P1_double_extinction_asserted'] is False
    assert data['ordinary_lychrel_construction_asserted'] is False
    assert data['arbitrary_auxiliary_termination_asserted'] is False
    assert data['finite_controls_used_as_infinitude_or_all_width_proof'] is False
    assert data['conditional_first_entry_bound_for_selected_family'] == 3
    assert data['minimum_initial_width_for_selected_family'] == '2L'
    assert [c['k'] for c in data['controls']] == [167, 276, 398, 507]


def compare(data, selection, controls):
    check_scope(data)
    assert data['selected_exponents'] == selection
    for saved, rebuilt in zip(data['controls'], controls):
        assert (saved['k'], saved['t']) == (rebuilt['k'], rebuilt['t'])
        assert saved['layers'] == rebuilt['layers']
        assert saved['exact_first_empty_phase'] == rebuilt['exact_first_empty_phase']
        k, t = saved['k'], saved['t']
        N = 7**(4*k+1)*17*59
        q, S = 3*4**t, 12*t+1
        assert int(saved['N']) == N and int(saved['base']) == (N-7)//2
        assert int(saved['stationary_pair_count']) == 696*7**(4*k)
        assert int(saved['lower_band_margin']) == 128*q-22*N-8*S-122 >= 0
        assert int(saved['upper_band_margin']) == 23*N-4*S+1-128*q >= 0
        assert int(saved['size_margin']) == N-36*S-105 >= 0
        assert saved['window_coordinates'] == list(map(str, (N-q, 2*q, N-4*q, 8*q-N, 3*N-16*q)))
        assert saved['extinction_bound'] == 2*t+6
        assert saved['exact_first_empty_phase'] <= saved['extinction_bound']
        assert saved['full_stationary_root_enumerated'] is False


def main():
    assert digest(BASELINE) == BASELINE_SHA
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2269
    data = json.loads((ROOT/CERTIFICATE).read_text())
    check_scope(data)
    for name, expected in data['source_sha256'].items():
        assert digest(name) == expected, name
    # Independent selection via the integer binary length, not repeated q growth.
    selection = []
    for k in range(1001):
        N = 7**(4*k+1)*17*59
        u = (N.bit_length()-1)//2
        assert 4**u <= N < 4**(u+1)
        t = u-2
        if 192*4**u >= 179*N and 192*4**u <= 181*N:
            selection.append({'k': k, 't': t, 'N_bits': N.bit_length()})
    controls = [independent_control(c['k'], c['t']) for c in data['controls']]
    compare(data, selection, controls)
    # Exact endpoint images and the margin formulas are independently expanded.
    maps = [(1, -1), (0, 2), (1, -4), (-1, 8), (3, -16)]
    ranges = []
    for a, b in maps:
        values = [1024*a+b*x for x in (179, 181)]
        ranges.append([min(values), max(values)])
    assert ranges == [[843, 845], [358, 362], [300, 308], [408, 424], [176, 208]]
    assert 128*F(179, 1024)-22 == 23-128*F(181, 1024) == F(3, 8)
    assert F(3, 8)*36-8 == F(44, 8) and F(3, 8)*105-122 == F(-661, 8)
    assert F(3, 8)*36-4 == F(76, 8) and F(3, 8)*105+1 == F(323, 8)
    mutations = []
    for label in ('missing_control', 'changed_frontier', 'wrong_first_empty', 'false_uniform_scope'):
        changed = deepcopy(data)
        if label == 'missing_control':
            changed['controls'].pop()
        elif label == 'changed_frontier':
            changed['controls'][0]['layers'][10]['sha256'] = '0'*64
        elif label == 'wrong_first_empty':
            changed['controls'][0]['exact_first_empty_phase'] -= 1
        else:
            changed['all_valuation_three_P1_double_extinction_asserted'] = True
        try:
            compare(changed, selection, controls)
        except AssertionError:
            mutations.append(label)
        else:
            raise AssertionError(('mutation accepted', label))
    report = {'status': 'mantissa_selection_and_complete_two_row_controls_reconstructed',
              'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
              'certificate': CERTIFICATE, 'certificate_sha256': digest(CERTIFICATE),
              'preserved_non_overview_direct_bindings': 2269,
              'preserved_unique_non_overview_paths': 2255,
              'imports_new_producer_arithmetic': False,
              'full_stationary_roots_enumerated': False,
              'finite_controls_used_as_unbounded_proof': False,
              'separate_mathematical_review_asserted_by_this_script': False,
              'ordinary_lychrel_construction_asserted': False,
              'controls': controls, 'selected_exponents': selection,
              'exact_window_coordinate_ranges': ranges,
              'mutation_rejections': mutations,
              'summary': {'complete_tail_controls': len(controls),
                          'normalized_frontiers_compared': sum(len(c['layers']) for c in controls),
                          'raw_row_columns': sum(c['raw_row_columns'] for c in controls),
                          'maximum_raw_stack_frontier': max(c['maximum_raw_stack_frontier'] for c in controls),
                          'selection_parameters': 1001,
                          'selected_parameters': len(selection),
                          'mutation_rejections': len(mutations)},
              'source_sha256': {p: digest(p) for p in SOURCES}}
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2269
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], **report['summary']}))


if __name__ == '__main__':
    main()
