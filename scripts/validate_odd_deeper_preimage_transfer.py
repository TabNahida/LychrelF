"""Independent raw-column products and literal digit-array witness replay."""
from collections import defaultdict
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import root_cycle, positive_odd_base
from lychrelf.stationary_arithmetic_classification import signed_powers
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_repeated_preimage_strips import rebuild, raw_edges, word_count

CHECKPOINT = 'results/recurrence_checkpoint_verification.json'
CHECKPOINT_SHA = '03a54a053f2753ef27956b10c388971f9250686c4578aab99c2a013be6db6c36'
ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
BOUND_FILES = {CHECKPOINT, 'docs/odd-deeper-preimage-transfer.md',
    'lychrelf/odd_deeper_preimage_transfer.py', 'scripts/certify_odd_deeper_preimage_transfer.py',
    'scripts/validate_odd_deeper_preimage_transfer.py', 'tests/test_odd_deeper_preimage_transfer.py',
    'lychrelf/odd_repeated_preimage_strips.py', 'scripts/validate_odd_repeated_preimage_strips.py',
    'lychrelf/auxiliary_stationary_rays.py', 'lychrelf/stationary_arithmetic_classification.py',
    'lychrelf/critical_odd_growth.py', 'lychrelf/odd_auxiliary_growth.py',
    'scripts/validate_critical_odd_growth.py', 'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py'}


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def live_states(graph):
    live = [None]*len(graph['layers'])
    live[-1] = set(graph['accepting'])
    for i in range(len(graph['edges'])-1, -1, -1):
        live[i] = {edge[0] for edge in graph['edges'][i] if edge[-1] in live[i+1]}
    return live


def compose(base, old):
    live = live_states(old)
    layers = [sorted((state, q, False) for state in live[0] for q in ROOTS)]
    transitions = []
    for i in range(len(old['edges'])):
        allowed = defaultdict(set)
        for source, output, _, target in old['edges'][i]:
            if target in live[i+1]:
                allowed[source].add((output, target))
        records, next_states = set(), set()
        for index, (old_source, state, changed) in enumerate(layers[-1]):
            for output, old_target in allowed[old_source]:
                for x, target in raw_edges(base, state, output):
                    key = (old_target, target, bool(changed or output != old['pattern'][i]))
                    next_states.add(key)
                    records.add((index, x, output, key))
        layer = sorted(next_states)
        ids = {state: j for j, state in enumerate(layer)}
        transitions.append(sorted((a, x, y, ids[z]) for a, x, y, z in records))
        layers.append(layer)
    accepted = set(old['accepting'])
    return {'layers': layers, 'edges': transitions,
            'accepting': [i for i, (state, _, changed) in enumerate(layers[-1])
                          if changed and state in accepted], 'pattern': old['pattern']}


def accepts_word(graph, word):
    states = set(range(len(graph['layers'][0])))
    for x, edges in zip(word, graph['edges']):
        states = {target for source, label, _, target in edges if source in states and label == x}
    return bool(states & set(graph['accepting']))


def verify_control(row):
    base = row['base']
    pattern = [reference['input_symbol'] for reference in root_cycle(base)]
    assert row['pair_count'] == len(pattern)
    graph = rebuild(base, True)
    graph['pattern'] = pattern
    maximum = 7 if base == 51 else 4 if base in (5, 767) else 3
    assert [control['depth'] for control in row['controls']] == list(range(3, maximum+1))
    for control in row['controls']:
        graph = compose(base, graph)
        assert control['graph_sha256'] == sha256(encode(graph)).hexdigest()
        assert control['states'] == sum(map(len, graph['layers']))
        assert control['edges'] == sum(map(len, graph['edges']))
        assert control['maximum_layer_states'] == max(map(len, graph['layers']))
        assert control['coaccessible_states'] == sum(map(len, live_states(graph)))
        assert control['accepted_words'] == word_count(base, graph)
        assert control['stationary_word_accepted'] is False
        assert not accepts_word(graph, pattern)
    raw_edges.cache_clear()


def verify_prefix_witness(saved):
    base, depth, phase = saved['base'], saved['depth'], saved['phase']
    walk = root_cycle(base)
    length = len(walk)
    pattern = [row['input_symbol'] for row in walk]
    assert len(saved['words']) == depth+1 and len(saved['carry_rows']) == depth
    assert saved['words'][-1] == pattern
    assert all(len(word) == length and word != pattern for word in saved['words'][:-1])
    for inputs, outputs, carries in zip(saved['words'], saved['words'][1:], saved['carry_rows']):
        assert len(carries) == length+1
        assert tuple(carries[0]) in ROOTS
        for x, y, state, target in zip(inputs, outputs, carries, carries[1:]):
            assert (x, tuple(target)) in raw_edges(base, tuple(state), y)
    old, new = saved['carry_rows'][0][phase:phase+2]
    reference = walk[(phase+1) % length]
    state = reference['state']
    r, normalized = state[4]+state[1]-state[0], new[4]+new[2]-new[3]
    if saved['event'] == 'three_height_failure':
        assert (normalized-r) % (base+1) not in (0, base//2, base+1-base//2)
    else:
        assert saved['event'] == 'twelve_landmark_failure'
        assert new[0] != old[1] or new[2] != old[3]
        modulus = 2*base+7
        code = 4*reference['coordinate'] % modulus
        assert code not in {sign*x % modulus for sign in (-1, 1) for x in (3, 5, 6, 7, 9, 11)}
        assert base == 51 and depth == 4 and phase == 35 and code == 10
    assert saved['necessary_prefix_path_only'] is True
    assert saved['finite_center_realizability_asserted'] is False


def digits(value, width, base):
    answer = []
    for _ in range(width):
        value, digit = divmod(value, base)
        answer.append(digit)
    assert value == 0
    return answer


def verify_literal(saved):
    base = saved['base']
    assert base == 51 and saved['source_width'] == 74
    assert saved['maps_to_first_stationary_prefix'] == 3
    assert saved['literal_finite_orbit'] is True and saved['infinite_survival_asserted'] is False
    assert len(saved['states']) == 4 and len(saved['carry_rows']) == 3 and len(saved['words']) == 4
    pattern = [row['input_symbol'] for row in root_cycle(base)]
    length = len(pattern)
    for t, ((value, width), word) in enumerate(zip(saved['states'], saved['words'])):
        assert width == 74+t
        source = digits(value, width, base)
        assert word == [source[i]+source[width-1-i] for i in range(length)]
        if t == 3:
            assert word == pattern
            break
        assert word != pattern
        sums, carries = [], [0]
        for a, z in zip(source, reversed(source)):
            carry, digit = divmod(a+z+carries[-1], base)
            carries.append(carry)
            sums.append(digit)
        assert carries[-1] == 0
        output, second = [], [1]
        for a, z in zip(sums, reversed(sums)):
            carry, digit = divmod(a+z+second[-1], base)
            second.append(carry)
            output.append(digit)
        output.append(second[-1])
        expected = sum(digit*base**i for i, digit in enumerate(output))
        assert saved['states'][t+1] == [expected, width+1]
        carry_row = [[carries[i], carries[width-i], second[i], second[width-i], output[width-i]]
                     for i in range(length+1)]
        assert saved['carry_rows'][t] == carry_row
    failures = []
    walk = root_cycle(base)
    for i, carry in enumerate(saved['carry_rows'][0][1:]):
        reference = walk[(i+1) % length]['state']
        r = reference[4]+reference[1]-reference[0]
        normalized = carry[4]+carry[2]-carry[3]
        delta = (normalized-r) % (base+1)
        if delta not in (0, 25, 27):
            failures.append({'phase': i, 'reference_rho': r, 'rho': normalized, 'residue_difference': delta})
    assert saved['height_failures'] == failures and failures
    assert failures[0] == {'phase': 26, 'reference_rho': 25, 'rho': 13, 'residue_difference': 40}


def verify(data, bindings=True):
    if bindings:
        assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1351
        assert set(data['source_hashes']) == BOUND_FILES
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    assert data['schema'] == 'odd-deeper-preimage-transfer-v1'
    assert data['maximum_critical_control_base'] == 1001
    expected = [base for base in range(5, 1002, 2) if positive_odd_base(base)
                and 3 in {5*x % (2*base+7) for x in signed_powers(2*base+7)}]
    assert [row['base'] for row in data['bases']] == expected
    for row in data['bases']:
        verify_control(row)
    nonempty = [row['base'] for row in data['bases'] if row['controls'][0]['accepted_words']]
    assert data['third_layer_nonempty_bases'] == nonempty == [5, 51, 767]
    assert [(w['depth'], w['event']) for w in data['prefix_witnesses']] == [
        (3, 'three_height_failure'), (4, 'twelve_landmark_failure')]
    for witness in data['prefix_witnesses']:
        verify_prefix_witness(witness)
    verify_literal(data['literal_three_height_counterexample'])
    for name in ('all_base_rank_bound_asserted', 'prefix_landmark_witness_finite_center_asserted',
                 'ordinary_lychrel_existence_asserted'):
        assert data[name] is False
    return {'passed': True, 'critical_control_bases': len(expected),
            'complete_deeper_graphs': sum(len(row['controls']) for row in data['bases']),
            'third_layer_nonempty_bases': nonempty, 'literal_three_map_witness_verified': True,
            'fourth_depth_landmark_witness_is_prefix_only': True}


def main():
    sys.setrecursionlimit(10000)
    path = ROOT/'results/odd_deeper_preimage_transfer_certificate.json.gz'
    data = json.loads(gzip.decompress(path.read_bytes()))
    report = verify(data)
    report.update(certificate_sha256=sha256(path.read_bytes()).hexdigest(), checkpoint=CHECKPOINT,
                  checkpoint_sha256=CHECKPOINT_SHA, preserved_non_overview_bindings=1351,
                  source_hashes=data['source_hashes'])
    (ROOT/'results/odd_deeper_preimage_transfer_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: value for key, value in report.items() if key != 'source_hashes'}))


if __name__ == '__main__':
    main()
