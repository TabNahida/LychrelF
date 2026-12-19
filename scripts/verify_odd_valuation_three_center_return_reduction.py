"""Exact controls for the conditional finite center-return graph reduction."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import independent_root, integer_columns
from lychrelf.auxiliary_stationary_rays import q_step

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
NOTE = 'docs/odd-valuation-three-center-return-reduction.md'
SCRIPT = 'scripts/verify_odd_valuation_three_center_return_reduction.py'
REPORT = 'results/odd_valuation_three_center_return_reduction.json'


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def canonical_hash(value):
    return sha256(json.dumps(value, separators=(',', ':')).encode()).hexdigest()


def raw_control():
    base, m = 147, 73
    refs, S = independent_root(base)
    sites = [j for j, (c, d, p) in enumerate(refs) if c == d and p == m]
    assert len(S) == 42 and sites == [9] and refs[9][:2] == (0, 0)
    P1 = list(S)
    P1[8] -= m
    P1[9] -= m
    roots = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
    frontier = set(product(roots, repeat=4))
    records = []
    for boundary in range(len(S)+1):
        records.append({'absolute_boundary': boundary, 'raw_stacks': len(frontier),
                        'complete_layer_sha256': canonical_hash(sorted(frontier))})
        if not frontier:
            break
        following = set()
        for stack in frontier:
            partial = [((), P1[boundary])]
            for row in stack:
                partial = [(path+(target,), x) for path, y in partial
                           for x, target in integer_columns(base, row, y)]
            following.update(path for path, _ in partial)
        frontier = following
    assert not frontier and records[-1]['absolute_boundary'] == 17
    integer_columns.cache_clear()
    return S, {'base': base, 'm': m, 'L': len(S), 'critical_indices': sites,
               'depth': 4, 'both_exterior_roots_retained': True,
               'all_terminal_carries_allowed': True, 'complete_layers': records,
               'first_empty_absolute_boundary': 17}


def digits(value, width, base):
    result = []
    for _ in range(width):
        value, d = divmod(value, base)
        result.append(d)
    assert value == 0
    return result


def literal_Q(value, width, base):
    """Perform both additions by digit columns, independent of integer reversal."""
    ds = digits(value, width, base)
    first, carry = [], 0
    for a, b in zip(ds, reversed(ds)):
        carry, low = divmod(a+b+carry, base)
        first.append(low)
    if carry:
        return None
    second, carry = [], 1
    for a, b in zip(first, reversed(first)):
        carry, low = divmod(a+b+carry, base)
        second.append(low)
    second.append(carry)
    result = sum(d*base**i for i, d in enumerate(second))
    return result, width+1


def full_graph(S):
    base, m, L = 147, 73, len(S)
    records, edges, failed, survived = [], [], 0, 0
    column_count = 0
    for T in range(1, 2*m, 2):
        value, width = 2*T*(base+1)+1, 3
        assert literal_Q(T, 2, base) == (value, width)
        trace = [(value, width)]
        for h in range(1, 2*L+1):
            nxt = literal_Q(value, width, base)
            assert nxt == q_step(value, width, base)
            column_count += width if nxt is None else 2*width
            if nxt is None:
                failed += 1
                records.append({'T': T, 'first_undefined_map': h,
                                'trace_sha256': canonical_hash(trace)})
                break
            value, width = nxt
            trace.append(nxt)
        else:
            survived += 1
            ds = digits(value, width, base)
            radial = [ds[j]+ds[-1-j] for j in range(L)]
            is_S = radial == S
            residual_digits = ds[L:-L]
            assert len(residual_digits) == 3
            residual = sum(d*base**i for i, d in enumerate(residual_digits))
            if is_S:
                U, remainder = divmod(residual-1, 2*(base+1))
                assert remainder == 0 and U % 2 and 1 <= U < 2*m
                edges.append([T, U])
            records.append({'T': T, 'first_undefined_map': None,
                            'horizon_has_S': is_S, 'residual_digits_low_first': residual_digits,
                            'trace_sha256': canonical_hash(trace)})
    assert (failed, survived, edges) == (25, 48, [])
    return {'vertices': m, 'horizon': 2*L, 'undefined_before_or_at_horizon': failed,
            'survive_horizon': survived, 'edges': edges, 'longest_path_edges': 0,
            'literal_addition_digit_columns': column_count,
            'all_steps_compared_with_integer_reversal_Q': True, 'vertex_records': records}


def failed_shortcut():
    base, horizon = 3507, 128
    histogram, capped = Counter(), []
    for T in range(1, base-1, 2):
        value, width = 2*T*(base+1)+1, 3
        for h in range(1, horizon+1):
            nxt = q_step(value, width, base)
            if nxt is None:
                histogram[h] += 1
                break
            value, width = nxt
        else:
            capped.append(T)
    assert len(capped) == 1689 and sum(histogram.values()) == 64
    return {'base': base, 'horizon': horizon, 'centers': 1753,
            'undefined_count': 64, 'still_defined_count': 1689,
            'first_undefined_map_histogram': sorted(histogram.items()),
            'capped_parameters_sha256': canonical_hash(capped),
            'termination_of_capped_paths_inferred': False,
            'graph_edges_inferred_from_early_termination_only': False,
            'empty_graph_reason': 'Frozen minimum entry width1391 exceeds kernel width3.'}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2300
    S, raw = raw_control()
    graph = full_graph(S)
    shortcut = failed_shortcut()
    sources = (BASELINE, NOTE, SCRIPT,
        'docs/odd-valuation-three-fourth-entry-center-filter.md',
        'results/odd_valuation_three_fourth_entry_center_filter.json',
        'docs/odd-valuation-three-four-row-cutoff-review.md',
        'docs/odd-higher-valuation-short-entry-review.md',
        'results/odd_higher_valuation_short_entry_validation.json',
        'docs/auxiliary-stationary-rays.md',
        'scripts/validate_odd_single_critical_depth.py',
        'lychrelf/auxiliary_stationary_rays.py')
    result = {'status': 'conditional_center_graph_exact_controls_verified',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'scope': 'Conditional on D4 no-recovery, horizon-four boundary, center filter and padding.',
        'separate_mathematical_review_recorded_at_creation': False,
        'complete_base147_raw_P1_fourth_predecessor_control': raw,
        'complete_base147_center_graph': graph,
        'failed_quick_termination_shortcut': shortcut,
        'all_bases_graph_acyclicity_asserted': False,
        'all_finite_seed_Q_termination_asserted': False,
        'new_ordinary_lychrel_construction_asserted': False,
        'inherited_producers_or_test_suites_rerun': False,
        'source_sha256': {name: digest(name) for name in sources}}
    assert preserve(baseline) == 2300
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'graph_vertices': graph['vertices'],
        'graph_edges': len(graph['edges']), 'raw_empty_boundary': raw['first_empty_absolute_boundary']}))


if __name__ == '__main__':
    main()
