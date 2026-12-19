"""Independently rebuild the base-1535 basin and exact entry exclusions.

The frozen audit language engine uses independent sum/difference columns and
subtracted central carry equations. The family checker uses Boolean column
enumeration and recursive middle flushing. No new producer arithmetic is imported.
"""
from functools import lru_cache
from itertools import product
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_critical_odd_growth import literal_q, value
from scripts.validate_odd_finite_entry import CenterAudit, clear_audit_caches
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/spatial_checkpoint_verification.json'
CHECKPOINT_SHA = '7f795005548805b0668efddf4977f02bd1b93d4664380b85ca289382b26c67d1'
BOUND_FILES = {CHECKPOINT, 'docs/base1535-growth.md',
    'lychrelf/base1535_growth.py', 'scripts/certify_base1535_growth.py',
    'scripts/validate_base1535_growth.py', 'tests/test_base1535_growth.py',
    'lychrelf/critical_odd_growth.py', 'lychrelf/odd_auxiliary_growth.py',
    'lychrelf/auxiliary_stationary_rays.py', 'lychrelf/stationary_plateau_buffers.py',
    'scripts/validate_critical_odd_growth.py', 'scripts/validate_odd_finite_entry.py',
    'scripts/validate_odd_repeated_preimage_strips.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
    'docs/critical-odd-growth.md', 'docs/auxiliary-stationary-rays.md',
    'docs/base767-growth.md', 'docs/base767-sharp-delay.md',
    'results/odd_interval_pulses_certificate.json.gz',
    'results/odd_interval_pulses_validation.json'}


def stationary_word():
    """Use the independently certified stationary word as a frozen premise."""
    saved = json.loads(gzip.decompress((ROOT/'results/odd_interval_pulses_certificate.json.gz').read_bytes()))
    row = next(item for item in saved['controls'] if item['base'] == 1535)
    assert row['pair_count'] == 360 and row['critical_sites'] == [[349,1]]
    pattern = row['patterns'][0]['intermediate_word']
    assert len(pattern) == 360
    return pattern


def verify_base(row, patterns=None):
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 10000))
    base = row['base']
    assert base == 1535
    pattern = row['stationary_pattern']
    if patterns is None:
        patterns = {1535: stationary_word()}
    assert pattern == patterns[base]
    length = len(pattern)
    assert row['pair_count'] == length
    audit = CenterAudit(base)
    ids, lengths = audit.import_nodes(row['nodes'])
    roots = row['avoiding_roots']
    assert 3 <= len(roots) <= 2*length
    assert all(type(i) is int and 0 <= i < len(ids) for i in roots)
    assert all(i == 0 or lengths[i] == length for i in roots)
    stationary = audit.singleton(pattern)
    assert ids[roots[0]] == stationary and roots[-1] == 0
    assert all(root != 0 for root in roots[:-1])
    flags, basin = [], 0
    for i, root in enumerate(roots):
        actual = ids[root]
        assert row['avoiding_counts'][i] == audit.cardinality(actual)
        basin = audit.join(basin, actual)
        if i+1 < len(roots):
            preimage = audit.pullback(actual)
            flags.append(audit.accepts(preimage, pattern))
            assert audit.subtract(preimage, stationary) == ids[roots[i+1]]
    assert len(row['avoiding_counts']) == len(roots)
    assert flags == row['stationary_in_preimage'] and flags[0] and not any(flags[1:])
    delay = len(roots)-2
    assert row['maximum_entry_delay'] == delay == 3
    assert 0 <= row['basin_root'] < len(ids) and basin == ids[row['basin_root']]
    assert audit.pullback(basin) == basin
    assert row['basin_word_count'] == audit.cardinality(basin)
    assert row['basin_node_count'] == audit.node_count(basin)
    boundary = row['boundary']
    assert len(boundary) == 2
    width, current = 2*length, basin
    for entry in boundary:
        width -= 1
        assert entry['source_width'] == width
        root = entry['root']
        assert type(root) is int and 0 <= root < len(ids)
        current = audit.pullback(current, width)
        assert current == ids[root]
        assert entry['radial_source_count'] == audit.cardinality(current)
    assert current == 0
    threshold = width+1
    assert threshold == 719
    assert row['minimum_initial_width_for_positive_depth'] == threshold > delay
    assert row['minimum_width_decrease_per_stripping'] == 2*length-delay > 0
    assert row['all_finite_width_S_growth_cycles_excluded'] is True
    assert row['exact_finite_boundary_language'] is True
    assert row['unclosed_prefix_paths_asserted_realizable'] is False
    return {'base': base, 'pair_count': length, 'maximum_entry_delay': delay,
        'minimum_initial_width_for_positive_depth': threshold,
        'minimum_width_decrease_per_stripping': 2*length-delay,
        'complete_basin_word_count': row['basin_word_count'],
        'complete_basin_node_count': row['basin_node_count'],
        'certificate_nodes': len(row['nodes']),
        'boundary_source_counts': [entry['radial_source_count'] for entry in boundary]}


def verify_entry_exclusions(records, pattern):
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 10000))
    assert [row['maps'] for row in records] == [1, 2, 3, 4]
    summaries = []
    for row in records:
        assert row['source_width'] == 719
        t, audit = row['maps'], CenterAudit(1535)
        ids, lengths = audit.import_nodes(row['nodes'])
        roots = row['roots']
        assert len(roots) == t+1
        assert all(type(i) is int and 0 <= i < len(ids) for i in roots)
        width, target = 719+t, 1
        if width % 2:
            target = audit.intern((x, target) for x in range(1535))
        for _ in range(width//2-360):
            target = audit.intern((x, target) for x in range(3069))
        for x in reversed(pattern):
            target = audit.intern(((x, target),))
        assert ids[roots[0]] == target
        counts = [audit.cardinality(target)]
        for j, root in enumerate(roots[1:], 1):
            target = audit.pullback(target, width-j)
            assert target == ids[root]
            counts.append(audit.cardinality(target))
        assert target == 0 and row['word_counts'] == counts
        summaries.append({'maps': t, 'source_width': 719,
                          'exact_source_count': 0, 'certificate_nodes': len(row['nodes'])})
    return summaries


def freeze(obj):
    return tuple(map(freeze, obj)) if isinstance(obj, list) else obj


@lru_cache(None)
def columns(q, x):
    c,d,e,f,p = q
    edges = []
    for C,D,E,F in product((0,1), repeat=4):
        u,v = x+c-1535*C, x+D-1535*d
        low, high = u+v+e-1535*E, u+v+F-1535*f
        if all(0 <= digit < 1535 for digit in (u,v,low,high)):
            edges.append((low+p, (C,D,E,F,high)))
    return tuple(edges)


def expand(stack, symbol):
    if not stack:
        yield (), ()
        return
    for output, target in columns(stack[0], symbol):
        for following, outputs in expand(stack[1:], output):
            yield (target,)+following, (output,)+outputs


@lru_cache(None)
def middle_exists(stack, center):
    """Delete the first layer and route its new middle pair through the rest."""
    if not stack:
        return True
    c,d,e,f,p = stack[0]
    if center is None:
        return c == d and e == f and middle_exists(stack[1:], p)
    D,z = divmod(2*center+c, 1535)
    F,low = divmod(2*z+e, 1535)
    if D != d or F != f:
        return False
    return any(middle_exists(following, None) for following, _ in expand(stack[1:], low+p))


def verify_family(row):
    pattern, pairs = row['stationary_pattern'], row['source_outer_pairs']
    assert pattern == stationary_word()
    assert len(pairs) == 360 and pairs != pattern
    assert all(type(x) is int and 0 <= x <= 3068 for x in pairs)
    assert row['repeated_center_digit'] == 0 and row['minimum_center_length'] == 0
    roots = ((0,0,1,0,0), (0,0,1,1,1))
    states = {(stack,0) for stack in product(roots, repeat=3)}
    layers = row['prefix_layers']
    assert len(layers) == 361 and freeze(layers[0]) == tuple(sorted(states))
    for i, (symbol, wanted) in enumerate(zip(pairs, pattern)):
        following = set()
        for stack, mask in states:
            for target, outputs in expand(stack, symbol):
                if outputs[-1] == wanted:
                    following.add((target, mask | int(outputs[0] != wanted) | 2*int(outputs[1] != wanted)))
        states = following
        assert freeze(layers[i+1]) == tuple(sorted(states)), ('prefix layer', i+1)
    assert len(states) == 8 and {mask for _,mask in states} == {3}
    current = {stack for stack,mask in states if mask == 3}
    unary = row['unary_layers']
    assert row['repeat_from'] == 3 and row['repeat_at'] == 4 and len(unary) == 5
    for k, record in enumerate(unary):
        assert freeze(record['states']) == tuple(sorted(current))
        even = any(middle_exists(stack, None) for stack in current)
        odd = any(middle_exists(stack, 0) for stack in current)
        assert record['even_acceptance'] is even and record['odd_zero_acceptance'] is odd
        assert odd and even
        current = {following for stack in current for following,_ in expand(stack, 0)}
    assert unary[3]['states'] == unary[4]['states']
    assert row['all_nonnegative_center_lengths_first_enter_S_at_time_three'] is True
    return {'complete_prefix_layers': len(layers), 'terminal_prefix_stacks': len(states),
            'unary_layer_sizes': [len(record['states']) for record in unary],
            'unary_fixed_point_begins_at_pair_count': 3}


def verify_literal(rows, pairs, pattern):
    assert [r['center_length'] for r in rows] == [0,1,2,3,4,5,6,7,8,16,31]
    low = [min(x,1534) for x in pairs]
    high = [x-y for x,y in zip(pairs,low)]
    for row in rows:
        word = low+[0]*row['center_length']+high[::-1]
        states, flags = [], []
        for t in range(4):
            states.append([value(word,1535),len(word)])
            flags.append([word[i]+word[-i-1] for i in range(360)] == pattern)
            if t != 3:
                word = literal_q(word,1535)
                assert word is not None
        assert row['states'] == states and row['S_prefix_flags'] == flags == [False,False,False,True]


def check_scope(data):
    assert data['schema'] == 'base1535-growth-v1'
    assert data['sharp_entry_delay'] == 3
    assert data['minimum_width_realizing_first_S_entry_at_time_three'] == 720
    assert data['sharp_at_every_width_at_least_720'] is True
    assert data['proved_minimum_initial_width'] == 720
    assert data['depth_theorem'] == 'S-depth k>=1 implies n>=720+717*(k-1)'
    assert data['mixed_block_count_growth_cycles_excluded'] is True
    assert data['width719_necessary_basin_boundary_is_not_realized_by_S_entry'] is True
    for key in ('arbitrary_Q_orbit_termination_asserted', 'ordinary_lychrel_existence_asserted',
                'all_critical_odd_bases_without_base_bound_asserted'):
        assert data[key] is False


def validate(data, hashes=True):
    check_scope(data)
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3408
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    pattern = stationary_word()
    row = verify_base(data['base_result'], {1535: pattern})
    entries = verify_entry_exclusions(data['entry_exclusions'], pattern)
    family = verify_family(data['family'])
    verify_literal(data['literal_controls'], data['family']['source_outer_pairs'], pattern)
    clear_audit_caches()
    columns.cache_clear()
    middle_exists.cache_clear()
    return {'status': 'base1535_growth_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': 3408, 'base_result': row,
        'exact_width719_entry_exclusions': entries,
        'family': family, 'literal_controls': len(data['literal_controls']),
        'sharp_entry_delay': 3, 'sharp_at_every_width_at_least_720': True,
        'proved_minimum_initial_width': 720, 'minimum_width_decrease_per_stripping': 717,
        'imports_producer_arithmetic': False, 'mixed_block_count_growth_cycles_excluded': True,
        'all_width_induction_is_written_mathematics_not_proof_assistant_formalization': True,
        'ordinary_lychrel_existence_asserted': False,
        'arbitrary_Q_orbit_termination_asserted': False}


def main():
    name = 'results/base1535_growth_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    report = validate(data)
    report.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/base1535_growth_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
