"""Independently verify even Q/F block algebra, reported edges, and failures.

This checker does not import producer arithmetic and does not repeat the
large census of nonedges. It replays every reported edge and every listed
lifetime example. All-width logical implications remain written proofs.
"""
from collections import deque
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
FROZEN_RAYS = 'results/auxiliary_even_stationarity_certificate.json.gz'
REQUIRED_BINDINGS = {
    CHECKPOINT, 'docs/even-auxiliary-growth.md', 'lychrelf/even_auxiliary_growth.py',
    'scripts/even_auxiliary_growth.cpp', 'scripts/even_auxiliary_critical_growth.cpp',
    'scripts/even_auxiliary_lifetime.cpp', 'scripts/certify_even_auxiliary_growth.py',
    'scripts/validate_even_auxiliary_growth.py', 'tests/test_even_auxiliary_growth.py',
    'tests/test_even_auxiliary_growth_validation.py', 'lychrelf/auxiliary_even_stationarity.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
}
Q_SCOPES = {4: 8, 12: 10, 14: 10, 24: 8, 34: 8}
F_SCOPES = {6: 8, 122: 6}


def digits(value, width, base):
    assert type(value) is int and type(width) is int and width >= 0 and 0 <= value < base**width
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    return result


def reverse(value, width, base):
    result = 0
    for digit in digits(value, width, base):
        result = base*result+digit
    return result


def apply_q(value, width, base):
    first = value+reverse(value, width, base)
    if first >= base**width:
        return None
    return first+reverse(first, width, base)+1, width+1


def apply_f(value, width, base):
    power = base**width
    first = value+reverse(value, width, base)
    if first < power:
        return None
    remainder = first-power
    second = remainder+reverse(remainder, width, base)+1
    return None if second >= power else ((base-1)*power+second, width+1)


def radial(value, width, pairs, base):
    assert 0 <= 2*pairs <= width
    word = digits(value, width, base)
    return [word[i]+word[-1-i] for i in range(pairs)]


def wrap(pattern, value, width, base, endpoint=0):
    low = [min(s, base-1) if endpoint == 0 else max(0, s-base+1) for s in pattern]
    high = [s-a for s, a in zip(pattern, low)]
    word = low+digits(value, width, base)+list(reversed(high))
    result = 0
    for digit in reversed(word):
        result = result*base+digit
    return result, len(word)


def decode(code, width, base):
    count = (2*base-1)**(width//2)*(base if width % 2 else 1)
    assert type(code) is int and 0 <= code < count
    sums = []
    for _ in range(width//2):
        code, symbol = divmod(code, 2*base-1)
        sums.append(symbol)
    return wrap(sums, code, width % 2, base)


def encode(value, width, base):
    symbols = radial(value, width, width//2, base)
    code = value//base**(width//2) % base if width % 2 else 0
    for symbol in reversed(symbols):
        code = code*(2*base-1)+symbol
    return code


def decision(base):
    modulus, value, seen = 2*base+7, 10 % (2*base+7), set()
    while value not in seen:
        if value in (1, modulus-1):
            return 'critical_tail_escape'
        if value in (3, modulus-3):
            return 'obstruction'
        seen.add(value)
        value = 2*value % modulus
    return 'root_cycle'


def read_frozen_rays():
    data = json.loads(gzip.decompress((ROOT/FROZEN_RAYS).read_bytes()))
    rays = {row['base']: row for row in data['finite_census']['rays']}
    for base, row in rays.items():
        states = [tuple(state) for state in row['states']]
        assert states[0] in ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
        assert row['kind'] == decision(base)
        assert len(states) == len(row['symbols'])+1
        assert states[-1] == states[row['cycle_start']]
        for q, z, symbol in zip(states, states[1:], row['symbols']):
            c, d, e, f, pending = q
            cc, dd, ee, ff, kk = z
            assert all(bit in (0, 1) for bit in (c, d, e, f, cc, dd, ee, ff))
            u, v = symbol+c-base*cc, symbol+dd-base*d
            low = u+v+e-base*ee
            assert all(0 <= digit < base for digit in (u, v, low, kk, pending))
            assert kk == u+v+ff-base*f and low+pending == symbol
        cut = row['cycle_start']
        assert row['prefix'] == row['symbols'][:cut] and row['period'] == row['symbols'][cut:]
    return rays


def block_values(pattern, base):
    high = low = 0
    for s in pattern:
        high = base*high+s
    for s in reversed(pattern):
        low = base*low+s
    return low, high


def verify_root_padding(row, ray):
    base, pattern, length = row['base'], row['pattern'], row['pair_count']
    assert ray['kind'] == 'root_cycle' and ray['cycle_start'] == 0
    assert pattern == ray['period'] and length == len(pattern) > 0
    u, v = block_values(pattern, base)
    power = base**length
    assert 0 <= u < power and 0 <= v < power
    d = u+reverse(v, length, base)+1-power
    j, remainder = divmod(v+reverse(u, length, base), base)
    assert 0 <= d < power and 0 <= j < power and remainder == 0
    assert radial(d+base**(length+1)*j, 2*length+1, length, base) == pattern
    assert pattern[-1] == base//2 == v % base
    assert d//base**(length-1) <= base//2
    # Check both normalized exterior branches, including no internal carry
    # propagation when V is incremented and no overflow in the D flank.
    for overflow in (0, 1):
        assert reverse(v+overflow, length, base) == reverse(v, length, base)+overflow*base**(length-1)
        low = d+overflow*base**(length-1)
        assert low < power
        assert radial(low+base**(length+1)*j, 2*length+1, length, base) == pattern[:-1]+[pattern[-1]+overflow]
    assert row == {'base': base, 'pattern': pattern, 'pair_count': length,
        'U': u, 'V': v, 'D': d, 'J': j, 'inner_Q_domain_required': True,
        'source_domain_equivalence_asserted': False, 'outer_overflow_branch_classified': True,
        'last_pair': base//2, 'outer_Q_always_defined': True,
        'unchanged_output_padding_iff_inner_Q_defined': True}


def verify_root_controls(record, roots):
    expected_rows = []
    for row in roots:
        base, pattern, length = row['base'], row['pattern'], row['pair_count']
        branches = [0, 0]
        for width in range(3):
            centers = ([0] if width == 0 else list(range(base)) if width == 1 else
                       [decode(code, 2, base)[0] for code in range(2*base-1)])
            for center in centers:
                overflow, h = divmod(center+reverse(center, width, base), base**width)
                for endpoint in (0, 1):
                    output = apply_q(*wrap(pattern, center, width, base, endpoint), base)
                    assert output is not None
                    value, n = output
                    assert n == width+2*length+1
                    assert radial(value, n, length, base) == pattern[:-1]+[pattern[-1]+overflow]
                    actual = value//base**length % base**(width+1)
                    assert actual == h+reverse(h, width, base)+1+overflow*base**width
                    branches[overflow] += 1
        expected_rows.append({'base': base, 'nonoverflow': branches[0], 'overflow': branches[1],
                              'controls': sum(branches)})
    assert record == {'center_widths': [0, 1, 2], 'endpoint_splits': 2, 'rows': expected_rows,
                      'total': sum(r['controls'] for r in expected_rows)}
    return record['total']


def verify_stationary_mismatches(records, roots):
    assert [r['base'] for r in records] == [r['base'] for r in roots]
    for row, root in zip(records, roots):
        base = row['base']
        state = apply_q(*apply_q(0, 0, base), base)
        new_pair = radial(*state, 1, base)[0]
        assert row == {'base': base, 'padding_first_pair': root['pattern'][0],
            'two_maps_from_empty': list(state), 'new_pair_from_empty': new_pair,
            'fully_stationary_orbit_obstructed': base != 4}
        if base == 4:
            assert new_pair == root['pattern'][0] == 2
        else:
            assert new_pair == 5 and root['pattern'][0] == base-3 != 5
    assert decision(8) == 'obstruction'


def verify_critical_head(row, ray):
    base, pattern, length = row['base'], row['pattern'], row['pair_count']
    assert ray['kind'] == 'critical_tail_escape' and pattern == ray['prefix']
    assert length == len(pattern) == ray['cycle_start'] and length > 0
    assert ray['states'][length] == [0, 1, 1, 0, base-1]
    u, v = block_values(pattern, base)
    power = base**length
    assert 0 <= u < power and 0 <= v+1 < power
    d = u+reverse(v+1, length, base)+1-power
    j, remainder = divmod(v+1+reverse(u, length, base), base)
    assert 0 <= d < power and 0 <= j < power and remainder == base-1
    assert radial(d+base**(length+1)*j, 2*length+1, length, base) == pattern
    assert row == {'base': base, 'pattern': pattern, 'pair_count': length,
        'U': u, 'V': v, 'D': d, 'J': j,
        'required_terminal_state': [0, 1, 1, 0, base-1],
        'identity': 'Q(A[c])=A[F(c)] on the F domain',
        'F_first_sum_requires_overflow': True, 'F_second_sum_requires_nonoverflow': True}


def verify_critical_controls(record, heads):
    successes = failures = 0
    for head in heads:
        base, pattern, length = head['base'], head['pattern'], head['pair_count']
        for width in range(3):
            count = (2*base-1)**(width//2)*(base if width % 2 else 1)
            for code in range(count):
                center, _ = decode(code, width, base)
                inner = apply_f(center, width, base)
                outer = apply_f(*wrap([base-1], center, width, base), base)
                assert (inner is None) == (outer is None)
                if inner is None:
                    failures += 1
                    continue
                assert radial(*outer, 1, base) == [base-1]
                assert outer[0]//base % base**inner[1] == inner[0]
                wrapped = apply_q(*wrap(pattern, center, width, base), base)
                assert wrapped is not None and radial(*wrapped, length, base) == pattern
                assert wrapped[0]//base**length % base**inner[1] == inner[0]
                # Independently check the complemented P-minus-overflow law.
                power = base**width
                x = power-1-center
                first = x+reverse(x, width, base)+1
                assert first < power
                second = first+reverse(first, width, base)
                assert second >= power
                assert base**(width+1)-1-inner[0] == second-power
                successes += 1
    assert record == {'literal_Q_head_F_controls': successes, 'literal_F_padding_controls': successes,
        'F_domain_failures_equivalent_under_padding': failures, 'center_widths': [0, 1, 2]}
    return successes, failures


def verify_counterexample(row, ray):
    base = 34
    source = wrap([15, 20, 42], 8, 1, base)
    first = apply_q(*source, base)
    second = apply_q(*first, base)
    pattern = ray['period']
    assert row == {'base': base, 'source_pair_sums': [15, 20, 42], 'source_middle_digit': 8,
        'source': list(source), 'first_Q': list(first), 'second_Q': list(second),
        'padding': pattern, 'nineteen_source_width_bound_transfers_to_this_base': False}
    assert source[1] == 7 < 2*len(pattern)
    assert radial(*first, len(pattern), base) == radial(*second, len(pattern), base) == pattern
    assert second[0]//base**len(pattern) % base == 1


def verify_graph_summary(adjacency, record):
    """Kahn elimination and longest-path dynamic programming, not producer DFS."""
    nodes = set(adjacency) | {target for choices in adjacency.values() for target, _ in choices}
    indegree = {node: 0 for node in nodes}
    distance = {node: 0 for node in nodes}
    for choices in adjacency.values():
        for target, _ in choices:
            indegree[target] += 1
    queue = deque(node for node in nodes if indegree[node] == 0)
    removed = 0
    while queue:
        source = queue.popleft()
        removed += 1
        for target, weight in adjacency.get(source, []):
            distance[target] = max(distance[target], distance[source]+weight)
            indegree[target] -= 1
            if indegree[target] == 0:
                queue.append(target)
    cyclic = removed != len(nodes)
    assert record['cycle_detected'] is cyclic
    witnesses = record['cycle_witness_nodes']
    assert witnesses == sorted(set(witnesses))
    if cyclic:
        assert record['maximum_path_block_weight'] is None and witnesses
        for witness in witnesses:
            assert witness in nodes
            seen, stack, returns = set(), [target for target, _ in adjacency.get(witness, [])], False
            while stack:
                node = stack.pop()
                if node == witness:
                    returns = True
                    break
                if node not in seen:
                    seen.add(node)
                    stack.extend(target for target, _ in adjacency.get(node, []))
            assert returns
    else:
        assert not witnesses
        assert record['maximum_path_block_weight'] == max(distance.values(), default=0)
    return cyclic


def verify_growth(rows, report, patterns, scopes, operation):
    assert [(r['base'], r['width']) for r in rows] == [(b, w) for b, limit in scopes.items() for w in range(limit+1)]
    assert len(report['rows']) == len(rows) and report['map'] == operation
    assert report['all_reported_edges_replayed'] is True
    assert report['second_independent_census_of_nonedges'] is False
    assert report['finite_absence_used_as_all_width_exclusion'] is False
    step = apply_q if operation == 'Q' else apply_f
    inputs = edge_count = cycle_count = 0
    for row, summary in zip(rows, report['rows']):
        base, width = row['base'], row['width']
        pattern, length = patterns[base], len(patterns[base])
        count = (2*base-1)**(width//2)*(base if width % 2 else 1)
        assert row['centers'] == count and row['period_pairs'] == length and row['maximum_blocks'] == 3
        failures = row['failures']
        assert len(failures) == 6*length and all(type(n) is int and n >= 0 for n in failures)
        assert sum(failures) <= count
        assert [r['blocks'] for r in row['returns']] == [1, 2, 3]
        adjacency, edge_counts = {}, []
        for ret in row['returns']:
            blocks = ret['blocks']
            assert ret['survivors'] == count-sum(failures[:2*length*blocks])
            assert len({a for a, _ in ret['edges']}) == len(ret['edges']) <= ret['survivors']
            for source, target in ret['edges']:
                assert type(source) is int and type(target) is int and 0 <= source < count and 0 <= target < count
                value, n = decode(source, width, base)
                for _ in range(2*length*blocks):
                    result = step(value, n, base)
                    assert result is not None
                    value, n = result
                pairs = length*blocks
                assert n == width+2*pairs and radial(value, n, pairs, base) == pattern*blocks
                center = value//base**pairs % base**width
                assert encode(center, width, base) == target
                adjacency.setdefault(source, []).append((target, blocks))
            edge_counts.append(len(ret['edges']))
            edge_count += len(ret['edges'])
        assert summary['base'] == base and summary['width'] == width and summary['centers'] == count
        assert summary['edge_counts'] == edge_counts
        cycle_count += verify_graph_summary(adjacency, summary)
        if operation == 'F' or base != 4:
            assert summary['cycle_detected'] is False
        inputs += count
    assert report['inputs'] == inputs
    return {'inputs': inputs, 'edges_replayed': edge_count, 'graphs': len(rows),
            'graphs_with_cycles': cycle_count, 'independent_complete_nonedges_census': False}


def verify_lifetimes(rows):
    assert [(r['base'], r['width']) for r in rows] == [(b, w) for b in (122, 140) for w in range(5)]
    expected_caps = {122: [0, 0, 1, 189, 390], 140: [0, 0, 0, 4, 6]}
    examples = 0
    for row in rows:
        base, width, cap = row['base'], row['width'], row['cap']
        count = (2*base-1)**(width//2)*(base if width % 2 else 1)
        assert row['count'] == count and cap == 1024
        assert row['capped'] == expected_caps[base][width] and 0 <= row['capped'] <= count
        assert 0 <= row['longest'] <= cap and (row['longest'] == cap) == bool(row['capped'])
        codes = row['examples']
        assert codes and len(codes) == len(set(codes)) and len(codes) <= 20
        for code in codes:
            state = decode(code, width, base)
            for _ in range(row['longest']):
                state = apply_q(*state, base)
                assert state is not None
            if row['longest'] < cap:
                assert apply_q(*state, base) is None
            examples += 1
    return {'recorded_examples_replayed': examples, 'cap_counts_independently_recensused': False,
            'cap_survivors_asserted_infinite': False}


def verify_failure(row, expected):
    base, code, width, successful = expected
    state = decode(code, width, base)
    assert row == {'base': base, 'initial_radial_code': code, 'initial_value': state[0],
        'initial_width': width, 'successful_maps': successful, 'failure_width': width+successful,
        'continuation_cap': 2000, 'cap_reached': False,
        'failure_condition': 'first sum is at least base**width'}
    for _ in range(successful):
        state = apply_q(*state, base)
        assert state is not None
    assert state[1] == row['failure_width'] and apply_q(*state, base) is None
    return successful


def check_scope(data):
    assert data['schema'] == 'even-auxiliary-growth-v1'
    for key in ('all_even_root_returns_two_branch_padding_proved',
                'completely_stationary_selected_root_ray_only_base_four',
                'eventually_periodic_pure_repdigit_family_only_base_four',
                'critical_F_padding_has_identical_source_domains'):
        assert data[key] is True
    for key in ('new_infinite_Q_seed_outside_base_four_proved', 'arbitrary_Q_orbit_termination_asserted',
                'all_S_growth_cycles_outside_base_four_excluded', 'cap_survivors_asserted_infinite',
                'ordinary_lychrel_existence_asserted', 'second_independent_census_of_nonedges',
                'finite_search_used_as_unbounded_proof'):
        assert data[key] is False


def validate(data, hashes=True):
    check_scope(data)
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1169
    assert REQUIRED_BINDINGS <= set(data['source_hashes'])
    if hashes:
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    rays = read_frozen_rays()
    roots = data['root_two_branch_constants']
    assert [r['base'] for r in roots] == [b for b in range(4, 151, 2) if decision(b) == 'root_cycle']
    for root in roots:
        verify_root_padding(root, rays[root['base']])
    controls = verify_root_controls(data['root_two_branch_controls'], roots)
    verify_stationary_mismatches(data['stationary_central_mismatches'], roots)
    verify_counterexample(data['nineteen_obstruction_counterexample'], rays[34])
    heads = data['critical_head_constants']
    assert [r['base'] for r in heads] == [6, 122, 140]
    for head in heads:
        verify_critical_head(head, rays[head['base']])
    defined, failed = verify_critical_controls(data['critical_controls'], heads)
    inputs = data['census_inputs']
    q_graphs = verify_growth(inputs['Q_growth'], data['Q_growth_graphs'],
                             {b: rays[b]['period'] for b in Q_SCOPES}, Q_SCOPES, 'Q')
    f_graphs = verify_growth(inputs['F_growth'], data['F_growth_graphs'],
                             {b: [b-1] for b in F_SCOPES}, F_SCOPES, 'F')
    lifetimes = verify_lifetimes(inputs['lifetimes'])
    witnesses = data['continued_failure_witnesses']
    assert len(witnesses) == 2
    failures = [verify_failure(row, expected) for row, expected in
                zip(witnesses, ((122, 23, 2, 1236), (140, 2250, 3, 1265)))]
    return {'status': 'even_auxiliary_growth_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': 1169, 'imports_producer_arithmetic': False,
        'root_paddings_checked': len(roots), 'root_literal_controls': controls,
        'critical_heads_checked': len(heads), 'critical_defined_controls': defined,
        'critical_domain_failure_controls': failed, 'critical_complement_controls': defined,
        'base34_literal_counterexample_replayed': True,
        'Q_growth': q_graphs, 'F_growth': f_graphs, 'lifetimes': lifetimes,
        'continued_failure_successful_maps': failures,
        'unbounded_arguments_bound_to_document_not_formalized': True,
        'ordinary_lychrel_existence_asserted': False,
        'new_infinite_Q_seed_outside_base_four_proved': False,
        'second_independent_census_of_nonedges': False, 'finite_search_used_as_unbounded_proof': False}


def main():
    name = 'results/even_auxiliary_growth_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    report = validate(data)
    report.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/even_auxiliary_growth_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
