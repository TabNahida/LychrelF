"""Rebuild all carry layers and exact middle closures without producer imports."""
from functools import lru_cache
from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_base767_growth import stationary_word
from scripts.validate_critical_odd_growth import AuditLanguages, literal_q, value
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/structure_checkpoint_verification.json'
CHECKPOINT_SHA = 'd00bbeb7ad1c6141a5f30bfbfe732e7a8e75446b03598ed45eff84874b951203'
BOUND_FILES = {CHECKPOINT, 'docs/base767-sharp-delay.md', 'docs/base767-growth.md',
    'lychrelf/base767_sharp_delay.py', 'scripts/certify_base767_sharp_delay.py',
    'scripts/validate_base767_sharp_delay.py', 'tests/test_base767_sharp_delay.py',
    'scripts/validate_base767_growth.py', 'scripts/validate_critical_odd_growth.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
    'lychrelf/auxiliary_stationary_rays.py', 'lychrelf/stationary_plateau_buffers.py',
    'lychrelf/critical_odd_growth.py'}


def freeze(obj):
    return tuple(map(freeze, obj)) if isinstance(obj, list) else obj


@lru_cache(None)
def columns(q, x):
    c,d,e,f,p = q
    edges = []
    for C,D,E,F in product((0,1), repeat=4):
        u,v = x+c-767*C, x+D-767*d
        low, high = u+v+e-767*E, u+v+F-767*f
        if all(0 <= digit < 767 for digit in (u,v,low,high)):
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
    D,z = divmod(2*center+c, 767)
    F,low = divmod(2*z+e, 767)
    if D != d or F != f:
        return False
    return any(middle_exists(following, None) for following, _ in expand(stack[1:], low+p))


def verify_family(row):
    pattern, pairs = row['stationary_pattern'], row['source_outer_pairs']
    assert pattern == stationary_word()
    assert len(pairs) == 66 and pairs != pattern
    assert all(type(x) is int and 0 <= x <= 1532 for x in pairs)
    assert row['repeated_center_digit'] == 142
    roots = ((0,0,1,0,0), (0,0,1,1,1))
    states = {(stack,0) for stack in product(roots, repeat=3)}
    layers = row['prefix_layers']
    assert len(layers) == 67 and freeze(layers[0]) == tuple(sorted(states))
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
    assert row['repeat_from'] == 4 and row['repeat_at'] == 5 and len(unary) == 6
    for k, record in enumerate(unary):
        assert freeze(record['states']) == tuple(sorted(current))
        even = any(middle_exists(stack, None) for stack in current)
        odd = any(middle_exists(stack, 142) for stack in current)
        assert record['even_acceptance'] is even and record['odd_142_acceptance'] is odd
        assert odd and even == (k >= 1)
        current = {following for stack in current for following,_ in expand(stack, 284)}
    assert unary[4]['states'] == unary[5]['states']
    assert row['all_positive_center_lengths_first_enter_S_at_time_three'] is True
    return {'complete_prefix_layers': len(layers), 'terminal_prefix_stacks': len(states),
            'unary_layer_sizes': [len(record['states']) for record in unary],
            'unary_fixed_point_begins_at_pair_count': 4}


def verify_minimal_width(row, pattern):
    assert row['source_width'] == 132 and row['time_three_first_entry_language_empty'] is True
    audit = AuditLanguages(767)
    ids, _ = audit.import_nodes(row['nodes'])
    records = row['horizons']
    assert [item['time'] for item in records] == [0,1,2,3]
    reached, counts = 0, []
    for item in records:
        t = item['time']
        chain = item['chain']
        assert len(chain) == t+1
        assert all(type(i) is int and 0 <= i < len(ids) for i in chain+[item['first_entry_root']])
        target, width = 1, 132+t
        if width % 2:
            target = audit.intern((x,target) for x in range(767))
        for _ in range(width//2-66):
            target = audit.intern((x,target) for x in range(1533))
        for x in reversed(pattern):
            target = audit.intern(((x,target),))
        assert target == ids[chain[0]]
        for j, saved in enumerate(chain[1:], 1):
            target = audit.predecessor(target, width-j)
            assert target == ids[saved]
        first = audit.subtract(target, reached)
        assert first == ids[item['first_entry_root']]
        count = audit.cardinality(first)
        assert item['first_entry_count'] == count
        counts.append(count)
        reached = audit.join(reached, target)
    assert counts == [1,46116860184273879039,23058430092136939520,0]
    return {'source_width': 132, 'first_entry_counts_at_times_zero_through_three': counts,
            'certificate_nodes': len(row['nodes'])}


def verify_literal(rows, pairs, pattern):
    assert [r['center_length'] for r in rows] == [1,2,3,4,5,6,7,8,16,31]
    low = [min(x,766) for x in pairs]
    high = [x-y for x,y in zip(pairs,low)]
    for row in rows:
        word = low+[142]*row['center_length']+high[::-1]
        states, flags = [], []
        for t in range(4):
            states.append([value(word,767),len(word)])
            flags.append([word[i]+word[-i-1] for i in range(66)] == pattern)
            if t != 3:
                word = literal_q(word,767)
                assert word is not None
        assert row['states'] == states and row['S_prefix_flags'] == flags == [False,False,False,True]


def check_scope(data):
    assert data['schema'] == 'base767-sharp-delay-v1'
    assert data['minimum_width_realizing_first_S_entry_at_time_three'] == 133
    assert data['maximum_entry_delay_three_is_sharp_at_arbitrarily_large_widths'] is True
    assert data['infinite_Q_survival_asserted'] is False
    assert data['ordinary_lychrel_existence_asserted'] is False


def validate(data, hashes=True):
    check_scope(data)
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1315
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    family = verify_family(data['family'])
    width = verify_minimal_width(data['width132_exclusion'], data['family']['stationary_pattern'])
    verify_literal(data['literal_controls'], data['family']['source_outer_pairs'], data['family']['stationary_pattern'])
    return {'status': 'base767_sharp_delay_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': 1315, 'family': family, 'minimal_width': width,
        'literal_controls': len(data['literal_controls']), 'imports_producer_arithmetic': False,
        'arbitrarily_large_widths_first_enter_S_at_time_three': True,
        'minimum_width_realizing_first_S_entry_at_time_three': 133,
        'infinite_Q_survival_asserted': False, 'ordinary_lychrel_existence_asserted': False}


def main():
    name = 'results/base767_sharp_delay_certificate.json.gz'
    report = validate(json.loads(gzip.decompress((ROOT/name).read_bytes())))
    report.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/base767_sharp_delay_validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
