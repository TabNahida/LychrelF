"""Independent preimage NFA/DFA equivalence and all-width padding audit."""
from collections import deque
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_output_language import add_columns, check_dfa_structure, preserve, whole_middle, whole_step

CHECKPOINT = 'results/language_checkpoint_verification.json'
CHECKPOINT_SHA = '3187e9591786828b3adb47214accf26c649b581271426515879b8c96f607a444'
CAP = 100000


def inverse_nfa(output_dfa, operation, alpha):
    """Enumerate high output digits and solve their inward carry equations."""
    output_rows, output_accepting = output_dfa['rows'], set(output_dfa['accepting'])
    grows = operation in ('F', 'P', 'R')
    rows = [[set() for _ in range(7)]]
    labels, index = [], {}
    def add(label):
        if label not in index:
            index[label] = len(rows)
            labels.append(label)
            rows.append([set() for _ in range(7)])
        return index[label]
    carries = (0, 1) if operation == 'F' else (int(operation in ('L', 'R')),)
    initial = frozenset(add((output_dfa['start'], alpha, high,
                            high if operation == 'F' else int(operation == 'P'))) for high in carries)
    for q, c, d, memory in labels:
        row = rows[index[(q, c, d, memory)]]
        for source_letter in range(4):
            low, high = source_letter % 2, source_letter // 2
            bottom = low + high + c
            for high_digit in (0, 1):
                inward = high_digit + 2*d - low - high
                if inward not in (0, 1):
                    continue
                output_letter = bottom % 2 + 2*(memory if grows else high_digit)
                following = output_rows[q][output_letter]
                if following >= 0:
                    row[source_letter].add(add((following, bottom // 2, inward,
                                               high_digit if grows else 0)))
        for symbol, source_center in ((4, []), (5, [0]), (6, [1])):
            output_bits, carry = add_columns(source_center, c)
            if carry != d:
                continue
            if grows:
                output_bits.append(memory)
            word = ([4] if not output_bits else [5 + output_bits[0]] if len(output_bits) == 1
                    else [output_bits[0] + 2*output_bits[1], 4])
            state = q
            for letter in word:
                state = output_rows[state][letter]
                if state < 0:
                    break
            if state in output_accepting:
                row[symbol].add(0)
    return rows, {0}, initial


def verify_inverse_stage(previous, stage):
    assert stage['operation'] in ('F', 'L', 'Z', 'P', 'R') and stage['alpha'] in (0, 1)
    claimed = stage['automaton']
    if claimed['accepting']:
        check_dfa_structure(claimed)
    else:
        assert claimed == {'rows': [[-1]*7], 'accepting': [], 'start': 0}
    nfa, accepting, initial = inverse_nfa(previous, stage['operation'], stage['alpha'])
    assert len(nfa) <= CAP
    first = initial, claimed['start']
    seen, queue, subsets = {first}, deque([first]), set()
    while queue:
        subset, state = queue.popleft()
        if subset:
            subsets.add(subset)
        assert bool(subset & accepting) == (state in claimed['accepting']), 'Preimage language mismatch'
        for symbol in range(7):
            following = frozenset(target for source in subset for target in nfa[source][symbol])
            successor = claimed['rows'][state][symbol] if state >= 0 else -1
            pair = following, successor
            if pair not in seen:
                seen.add(pair); queue.append(pair)
    assert len(subsets) <= CAP
    counts = {'nfa': len(nfa), 'subset': len(subsets), 'reduced': len(claimed['rows'])}
    assert stage['counts'] == counts
    return {**counts, 'equivalence_product_states': len(seen), 'complete': True}


def verify_intersection(saved, left, right):
    pairs = [(left['start'], right['start'])]
    index, rows, accepting = {pairs[0]: 0}, [], []
    for i, (a, b) in enumerate(pairs):
        if a in left['accepting'] and b in right['accepting']:
            accepting.append(i)
        row = []
        for symbol in range(7):
            target = left['rows'][a][symbol], right['rows'][b][symbol]
            if min(target) < 0:
                row.append(-1)
                continue
            if target not in index:
                index[target] = len(pairs); pairs.append(target)
            row.append(index[target])
        rows.append(row)
    assert saved == {'complete': True, 'states': [list(pair) for pair in pairs],
                     'successors': rows, 'accepting_indices': accepting, 'empty': not accepting}
    assert not accepting
    return {'states': len(pairs), 'complete_edges': sum(x >= 0 for row in rows for x in row),
            'accepting_states': 0, 'empty': True}


def verify_controls(controls):
    assert [(row['gap'], row['input']) for row in controls] == [(0, [3, 2]), (1, [1, 1]), (2, [173, 8]), (3, [73, 7]), (0, [30, 5])]
    additions = 0
    for row in controls:
        number = whole_middle(*row['input'], 0, 95)
        trace = []
        path = [((125, 96), 0), ((0, 95), 1)]*row['gap']
        path += [((125, 96), 0), ((0, 96), 1), ((3, 96), 0), ((6, 96), 1)]
        for target, growth in path:
            number, middle = whole_step(number, target, growth)
            trace.append(middle)
            additions += 1
        assert row['result'] == {'output': trace[-1], 'trace': trace}
        value, width = trace[-1]
        digits = format(value, f'0{width}b')
        guarded = len(digits) >= 6 and digits.startswith('000') and digits.endswith('000')
        assert row['three_zero_guards'] is guarded and guarded == (row['gap'] == 3)
    assert [row['result']['output'] for row in controls] == [[0, 4], [0, 4], [540, 12], [0, 12], [24, 7]]
    return {'whole_integer_additions': additions, 'sharpness_gaps': [0, 1, 2],
            'nonvacuous_three_wait_control': [73, 7]}


def validate(certificate, check_hashes=True):
    assert certificate['schema'] == 'binary-backward-padding-v1'
    assert certificate['state_cap'] == CAP
    assert certificate['universal_three_wait_recovery_padding_proved'] is True
    assert certificate['arbitrary_finite_wait_padding_after_I_proved'] is True
    assert certificate['arbitrary_wait_infinite_return_exclusion_asserted'] is False
    assert certificate['palindrome_avoidance_assumed'] is False
    assert hashlib.sha256((ROOT / CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT / CHECKPOINT).read_text()))
    assert preserved == 901
    if check_hashes:
        for path, expected in certificate['source_hashes'].items():
            assert hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == expected, path
    target = {'rows': [[1, 3, 3, 3, 4, 4, 4], [2, 3, 3, 3, 4, 4, 4],
                       [-1, 3, 3, 3, 4, 4, 4], [3, 3, 3, 3, 4, 4, 4], [-1]*7],
              'accepting': [4], 'start': 0}
    assert certificate['unsafe_output_automaton'] == target
    check_dfa_structure(target)
    expected_ops = [('F', 0), ('Z', 0), ('R', 1), ('L', 0)] + [('P', 1), ('L', 0)]*3
    stages = certificate['backward_stages']
    assert [(stage['operation'], stage['alpha']) for stage in stages] == expected_ops
    previous, results, bad_sources = target, [], []
    for phase, stage in enumerate(stages):
        assert stage['phase'] == phase
        results.append(verify_inverse_stage(previous, stage))
        previous = stage['automaton']
        if phase in (3, 5, 7):
            bad_sources.append(previous)
    assert [row['reduced'] for row in results] == [5, 7, 13, 28, 48, 111, 132, 251, 382, 1]
    assert previous['accepting'] == []
    frozen = json.loads(gzip.decompress((ROOT / 'results/binary_output_language_certificate.json.gz').read_bytes()))
    image = frozen['stages'][-1]['automaton']
    intersections = certificate['short_gap_intersections_with_I']
    assert [row['gap'] for row in intersections] == [0, 1, 2]
    checked = [verify_intersection(row['product'], bad, image) for row, bad in zip(intersections, bad_sources)]
    assert [row['states'] for row in checked] == [15, 17, 18]
    controls = verify_controls(certificate['whole_integer_controls'])
    return {'status': 'passed', 'preserved_non_overview_bindings': preserved,
            'imports_new_producer_arithmetic': False, 'preimage_equivalences': results,
            'short_gap_intersections_with_I': checked, 'whole_integer_controls': controls,
            'universal_three_wait_recovery_padding_proved': True,
            'arbitrary_finite_wait_padding_after_I_proved': True,
            'arbitrary_wait_infinite_return_exclusion_asserted': False}


def main():
    path = ROOT / 'results/binary_backward_padding_certificate.json.gz'
    result = validate(json.loads(gzip.decompress(path.read_bytes())))
    result['certificate_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / 'results/binary_backward_padding_validation.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
