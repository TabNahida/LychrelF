"""Rebuild every recorded carry DAG by forward digit addition, independently."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
CHECKPOINT = 'results/auxiliary_checkpoint_verification.json'
CHECKPOINT_SHA = '659f70e8a32e23fd2cd4cdf484853e726942db2f8413aa9f71354f9c306be8c1'
BOUND_FILES = {
    'docs/odd-auxiliary-growth.md', 'lychrelf/odd_auxiliary_growth.py',
    'scripts/probe_odd_auxiliary_growth.py', 'scripts/validate_odd_auxiliary_growth.py',
    'tests/test_odd_auxiliary_growth.py', 'scripts/odd_auxiliary_growth_search.cpp',
    'lychrelf/auxiliary_stationary_rays.py', 'docs/auxiliary-stationary-rays.md',
    'docs/auxiliary-growth-returns.md',
}


def forward(base, state, symbol):
    c, d, e, f, pending = state
    cc, u = divmod(symbol+c, base)
    result = []
    for dd in (0, 1):
        v = symbol+dd-base*d
        if not 0 <= v < base:
            continue
        ee, a = divmod(u+v+e, base)
        for ff in (0, 1):
            k = u+v+ff-base*f
            if 0 <= k < base:
                result.append((a+pending, (cc, dd, ee, ff, k)))
    return result


def group(modulus):
    values, value = set(), 1
    while value not in values:
        values.add(value)
        value = 2*value % modulus
    return values | {-x % modulus for x in values}


def root_pattern(base):
    m, modulus = base//2, 2*base+7
    table = {}
    for flags, ks in (((0, 0, 1, 1), range(m+1)), ((0, 1, 1, 0), range(m, base)),
                      ((1, 0, 0, 1), range(m+1)), ((1, 1, 0, 0), range(m, base))):
        for k in ks:
            c, d, _, f = flags
            table[(k+(base+3)*c+d-f-base-1) % modulus] = flags+(k,)
    w, pattern, critical = base+6, [], []
    while True:
        q, z = table[w], table[-2*w % modulus]
        s = base*(1+q[1])-q[4]-1-z[1]
        assert (s, z) in forward(base, q, s)
        if 2*s+q[0]+z[1]-base*(z[0]+q[1]) == base-1:
            critical.append(len(pattern))
        pattern.append(s)
        w = -2*w % modulus
        if w == base+6:
            return pattern, critical


def verify_relation(base, pattern, options, record, product_output):
    roots = [((0, 0, 1, 0, 0), False), ((0, 0, 1, 1, 1), False)]
    layers = [[(tuple(q), flag) for q, flag in layer] for layer in record['layers']]
    assert layers[0] == roots and len(layers) == len(pattern)+1
    assert len(record['edges']) == len(pattern) and record['output_product'] is product_output
    every_input = True
    for i, required in enumerate(pattern):
        allowed = set(options[i]) if product_output else {required}
        raw, targets = set(), set()
        for a, (q, changed) in enumerate(layers[i]):
            for symbol in range(2*base-1):
                for output, z in forward(base, q, symbol):
                    if output in allowed:
                        key = z, changed or output != required
                        raw.add((a, symbol, output, key))
                        targets.add(key)
                        if not product_output and symbol not in options[i]:
                            every_input = False
        assert layers[i+1] == sorted(targets)
        indices = {key: j for j, key in enumerate(layers[i+1])}
        expected = sorted((a, symbol, output, indices[z]) for a, symbol, output, z in raw)
        assert [tuple(edge) for edge in record['edges'][i]] == expected
    assert record['every_input_in_product'] == (None if product_output else every_input)
    return layers, every_input


def reverse(value, width, base):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base*result+digit
    assert value == 0
    return result


def q_step(value, width, base):
    first = value+reverse(value, width, base)
    return None if first >= base**width else (first+reverse(first, width, base)+1, width+1)


def verify_counterexample(record):
    states = [tuple(state) for state in record['states']]
    assert record['base'] == 5 and states[0] == (558671775, 16)
    assert states[1:] == [q_step(*states[0], 5), q_step(*states[1], 5)]
    prefixes = [[value//5**i % 5+value//5**(width-1-i) % 5 for i in range(8)]
                for value, width in states]
    pattern, _ = root_pattern(5)
    assert record['radial_prefixes'] == prefixes and record['stationary_pattern'] == pattern
    assert prefixes[1] != pattern and prefixes[2] == pattern
    assert record['backward_S_persistence_is_false'] is True
    assert record['depth_bound_counterexample'] is False and states[0][1] >= 16
    assert record['infinite_survival_asserted'] is False


def verify_search(record):
    assert record['source_width_range'] == [0, 12] and record['map_limit'] == 32
    assert record['independent_second_census_through_width'] == 6
    assert record['independent_second_full_census_asserted'] is False
    assert record['finite_census_used_as_unbounded_proof'] is False
    assert [row['width'] for row in record['rows']] == list(range(13))
    maximum = 0
    for row in record['rows']:
        width = row['width']
        count = 9**(width//2)*(5 if width % 2 else 1)
        failures = row['failures_by_attempt']
        assert row['radial_sources'] == count and len(failures) == 32
        assert all(type(value) is int and value >= 0 for value in failures)
        assert row['survivors_16'] == count-sum(failures[:16])
        assert row['survivors_32'] == count-sum(failures) == 0
        assert row['sixteen_map_S_returns'] == 0
        maximum = max(maximum, max(i for i, value in enumerate(failures) if value))
        if width <= 6:
            independent = [0]*32
            for code in range(count):
                remaining, value = code, 0
                for i in range(width//2):
                    remaining, symbol = divmod(remaining, 9)
                    low = min(symbol, 4)
                    value += low*5**i+(symbol-low)*5**(width-1-i)
                if width % 2:
                    value += remaining*5**(width//2)
                state = value, width
                for elapsed in range(32):
                    state = q_step(*state, 5)
                    if state is None:
                        independent[elapsed] += 1
                        break
                else:
                    raise AssertionError('unexpected surviving source in independent small census')
            assert independent == failures
    assert record['total_radial_sources'] == sum(row['radial_sources'] for row in record['rows']) == 930021
    return {'total_radial_sources': 930021, 'all_terminate_within_32_attempts': True,
            'largest_successful_map_count': maximum,
            'independent_second_census_through_width': 6,
            'independent_second_full_census_asserted': False}


def validate(data, hashes=True):
    assert data['schema'] == 'odd-auxiliary-growth-v1' and data['maximum_base'] == 201
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1169
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    for key in ('obstruction_for_all_noncritical_bases_asserted',
                'all_odd_Q_orbits_terminate_asserted', 'ordinary_lychrel_existence_asserted'):
        assert data[key] is False
    bases = [b for b in range(3, 202, 2) if 5 not in group(2*b+7)]
    assert [row['base'] for row in data['bases']] == bases
    proved, unresolved = [], []
    merging = {(0, 0, e, f, 1-e+f) for e in (0, 1) for f in (0, 1)}
    state_count = edge_count = 0
    for row in data['bases']:
        base = row['base']
        pattern, critical = root_pattern(base)
        options = [sorted((s, s-base//2 if s < base-1 else s+base//2)) for s in pattern]
        assert row['pattern'] == pattern and row['pair_count'] == len(pattern)
        assert row['T_options'] == options and row['critical_second_sum_indices'] == critical
        assert row['critical_arithmetic_criterion'] == bool(critical) == (
            3 in {5*x % (2*base+7) for x in group(2*base+7)})
        pre, contained = verify_relation(base, pattern, options, row['preimage_relation'], False)
        image, _ = verify_relation(base, pattern, options, row['image_product_relation'], True)
        closures = []
        for state, changed in image[-2]:
            c, d, e, f, pending = state
            for x in range(base):
                z = 2*x+c-base*d
                y = 2*z+e-base*f
                if 0 <= z < base and 0 <= y < base and y+pending in options[-1]:
                    closures.append({'state': list(state), 'changed_before_center': changed,
                                     'source_center': x, 'output_last_pair': y+pending})
        assert row['short_source_closures'] == closures
        premises = {
            'preimage_S_inputs_are_in_T': contained,
            'preimage_S_final_states_are_merging_boundaries': bool(pre[-1]) and
                                                            all(q in merging for q, _ in pre[-1]),
            'Q_image_intersection_T_only_S': bool(image[-1]) and all(not flag for _, flag in image[-1]),
            'short_source_cannot_output_T': not closures}
        assert row['premises'] == premises
        assert row['all_width_growth_obstruction_proved'] == all(premises.values())
        (proved if all(premises.values()) else unresolved).append(base)
        for name in ('preimage_relation', 'image_product_relation'):
            state_count += sum(map(len, row[name]['layers']))
            edge_count += sum(map(len, row[name]['edges']))
    assert data['proved_obstruction_bases'] == proved and data['unresolved_bases'] == unresolved
    verify_counterexample(data['base_five_counterexample'])
    search_report = verify_search(data['base_five_search'])
    return {'status': 'odd_auxiliary_growth_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 1169,
            'positive_bases_checked': len(bases), 'proved_obstruction_bases': proved,
            'unresolved_bases': unresolved, 'layer_states': state_count, 'layer_edges': edge_count,
            'imports_producer_arithmetic': False,
            'base_five_literal_counterexample_replayed': True, 'base_five_search': search_report,
            'all_width_temporal_theorem_requires_written_proof_review': True,
            'obstruction_for_all_noncritical_bases_asserted': False,
            'all_odd_Q_orbits_terminate_asserted': False,
            'ordinary_lychrel_existence_asserted': False}


def main():
    name = 'results/odd_auxiliary_growth.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    report = validate(data)
    report.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/odd_auxiliary_growth_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
