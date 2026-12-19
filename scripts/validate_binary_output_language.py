"""Independent finite-center image equivalence and output-preimage audit."""
from collections import deque
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CAP = 100000
CHECKPOINT = 'results/guard_checkpoint_verification.json'
CHECKPOINT_SHA = 'cd8bdb5f31f13395dd0383ea4e4a3b375356f410870701a67b03ce12314beae2'
UNIVERSAL = {'rows': [[0, 0, 0, 0, 1, 1, 1], [-1]*7], 'accepting': [1], 'start': 0}


def digest(path):
    return hashlib.sha256((ROOT / path).read_bytes()).hexdigest()


def preserve(record):
    count = 0
    for key, item in record.items():
        if key == 'overview_documents_sha256':
            continue
        if key.endswith('sha256') and isinstance(item, dict):
            for path, expected in item.items():
                assert digest(path) == expected, path
                count += 1
        elif key.endswith('_sha256') and isinstance(item, str) and isinstance(record.get(key[:-7]), str):
            assert digest(record[key[:-7]]) == item, record[key[:-7]]
            count += 1
        elif isinstance(item, dict):
            count += preserve(item)
    return count


def unpack(value, width):
    return [(value >> bit) & 1 for bit in range(width)]


def integer(bits):
    return sum(bit * 2**i for i, bit in enumerate(bits))


def add_columns(bits, carry=0):
    result = []
    for a, b in zip(bits, reversed(bits)):
        total = a + b + carry
        result.append(total % 2)
        carry = total // 2
    return result, carry


def image_nfa(previous, operation, alpha):
    """One phase, derived by enumerating output digits and solving carries."""
    old, accepting, start = previous['rows'], set(previous['accepting']), previous['start']
    grows = operation in ('F', 'P', 'R')
    high_choices = (0, 1) if operation == 'F' else (int(operation in ('L', 'R')),)
    # States 0 and 1 are terminal acceptance and a required empty terminator.
    rows = [[set() for _ in range(7)] for _ in range(2)]
    rows[1][4].add(0)
    labels, index = [], {}
    def add(label):
        if label not in index:
            index[label] = len(rows)
            labels.append(label)
            rows.append([set() for _ in range(7)])
        return index[label]
    starts = {add((start, alpha, h, h if operation == 'F' else int(operation == 'P')))
              for h in high_choices}
    for label in labels:
        q, c, d, memory = label
        row = rows[index[label]]
        for input_letter, successor in enumerate(old[q][:4]):
            if successor < 0:
                continue
            low, high = input_letter % 2, input_letter // 2
            bottom = low + high + c
            for high_digit in (0, 1):
                inward = high_digit + 2*d - low - high
                if inward not in (0, 1):
                    continue
                output_letter = bottom % 2 + 2*(memory if grows else high_digit)
                row[output_letter].add(add((successor, bottom // 2, inward, high_digit if grows else 0)))
        for symbol, center in ((4, []), (5, [0]), (6, [1])):
            if old[q][symbol] not in accepting:
                continue
            output, carry = add_columns(center, c)
            if carry != d:
                continue
            if grows:
                output.append(memory)
            if len(output) < 2:
                row[4 if not output else 5 + output[0]].add(0)
            else:
                row[output[0] + 2*output[-1]].add(1)
    return rows, {0}, frozenset(starts)


def nfa_step(rows, states, symbol):
    return frozenset(target for state in states for target in rows[state][symbol])


def check_dfa_structure(dfa):
    rows, accepting, start = dfa['rows'], set(dfa['accepting']), dfa['start']
    assert rows and isinstance(start, int) and 0 <= start < len(rows)
    assert dfa['accepting'] == sorted(accepting) and accepting <= set(range(len(rows)))
    assert all(len(row) == 7 and all(type(x) is int and -1 <= x < len(rows) for x in row) for row in rows)
    seen, queue = {start}, deque([start])
    while queue:
        for target in rows[queue.popleft()]:
            if target >= 0 and target not in seen:
                seen.add(target); queue.append(target)
    assert len(seen) == len(rows)
    # Refine the complete DFA, including the implicit rejecting sink.
    complete = [list(row) for row in rows] + [[len(rows)]*7]
    complete = [[len(rows) if target == -1 else target for target in row] for row in complete]
    colors = [int(i in accepting) for i in range(len(complete))]
    while True:
        signatures = [(colors[i], tuple(colors[target] for target in row)) for i, row in enumerate(complete)]
        values = {signature: i for i, signature in enumerate(sorted(set(signatures)))}
        following = [values[signature] for signature in signatures]
        if len(set(following)) == len(set(colors)):
            break
        colors = following
    assert len(set(following)) == len(rows) + 1, 'Claimed partial DFA is not minimal or has a dead state'


def verify_image_stage(previous_dfa, stage):
    """Check one saved DFA against an independently reconstructed image NFA."""
    assert stage['operation'] in ('L', 'F', 'P') and stage['alpha'] in (0, 1)
    saved = stage['automaton']
    check_dfa_structure(saved)
    rows, accepting, initial = image_nfa(previous_dfa, stage['operation'], stage['alpha'])
    dfa_rows, dfa_accepting = saved['rows'], set(saved['accepting'])
    initial_pair = initial, saved['start']
    seen, queue = {initial_pair}, deque([initial_pair])
    subsets = set()
    while queue:
        states, claimed = queue.popleft()
        if states:
            subsets.add(states)
        assert bool(states & accepting) == (claimed in dfa_accepting), 'Image languages disagree'
        for symbol in range(7):
            following = nfa_step(rows, states, symbol)
            target = dfa_rows[claimed][symbol] if claimed >= 0 else -1
            pair = following, target
            if pair not in seen:
                seen.add(pair); queue.append(pair)
    assert stage['counts'] == {'nfa': len(rows), 'subset': len(subsets), 'minimal': len(dfa_rows)}
    return {'operation': stage['operation'], 'alpha': stage['alpha'],
            'nfa_states': len(rows), 'nonempty_subsets': len(subsets),
            'minimal_dfa_states': len(dfa_rows), 'equivalence_product_states': len(seen),
            'explicit_terminal_symbols_checked': [4, 5, 6]}


def query_operations(gap):
    assert type(gap) is int and 0 <= gap <= 4
    return (('L', 1), ('F', 0), ('L', 1), ('P', 1)) + (('L', 0), ('P', 1))*gap


def query_initials(gap):
    ops = query_operations(gap)
    result = []
    for free in (0, 1):
        low = sum(alpha * 2**t for t, (_, alpha) in enumerate(ops))
        high = sum((free if t == 1 else int(op == 'L')) * 2**t for t, (op, _) in enumerate(ops))
        memory = sum((free if t == 1 else int(op == 'P')) * 2**t for t, (op, _) in enumerate(ops))
        result.append((low, high, memory))
    return set(result)


@lru_cache(maxsize=8192)
def query_edges(gap, state, input_symbol):
    c, d, memory = state
    current = {(input_symbol % 2, input_symbol // 2, 0, 0, 0)}
    for phase, (operation, _) in enumerate(query_operations(gap)):
        grows = operation in ('F', 'P')
        following = set()
        for low, high, new_c, new_d, new_memory in current:
            bottom = low + high + ((c >> phase) & 1)
            for high_digit in (0, 1):
                inward = high_digit + 2*((d >> phase) & 1) - low - high
                if inward not in (0, 1):
                    continue
                following.add((bottom % 2, ((memory >> phase) & 1) if grows else high_digit,
                    new_c + (bottom // 2) * 2**phase, new_d + inward * 2**phase,
                    new_memory + (high_digit * 2**phase if grows else 0)))
        current = following
    return {( (nc, nd, nk), (a, z)) for a, z, nc, nd, nk in current}


def query_center(gap, state, width, value):
    c, d, memory = state
    digits = unpack(value, width)
    for phase, (operation, _) in enumerate(query_operations(gap)):
        digits, high = add_columns(digits, (c >> phase) & 1)
        if high != ((d >> phase) & 1):
            return None
        if operation in ('F', 'P'):
            digits.append((memory >> phase) & 1)
    return [integer(digits), len(digits)]


def direct_query(gap, value, width):
    digits = unpack(value, width)
    for operation, alpha in query_operations(gap):
        digits, carry = add_columns(digits, alpha)
        if operation == 'L' and not carry or operation == 'P' and carry:
            return None
        if operation == 'F':
            digits.append(carry)
        elif operation == 'P':
            digits.append(1)
    return [integer(digits), len(digits)]


def verify_query(query):
    # Accept both in-memory tuple records and their JSON array representation.
    query = json.loads(json.dumps(query))
    gap = query['gap']
    ops = query_operations(gap)
    target_value, target_width = query['output']
    source_width = target_width - sum(operation in ('F', 'P') for operation, _ in ops)
    assert source_width == query['source_width'] >= 0
    assert 0 <= target_value < 1 << target_width
    assert query['complete'] is True
    states = query_initials(gap)
    expected_levels = [sorted(states)]
    assert len(query['transitions']) == source_width // 2
    edge_count = 0
    for depth, saved in enumerate(query['transitions']):
        wanted = (target_value >> depth & 1, target_value >> (target_width - 1 - depth) & 1)
        edges = {(state, symbol, target) for state in states for symbol in range(4)
                 for target, output in query_edges(gap, state, symbol) if output == wanted}
        recorded = [(tuple(state), symbol, tuple(target)) for state, symbol, target in saved]
        assert len(recorded) == len(set(recorded)) and set(recorded) == edges
        states = {edge[2] for edge in edges}
        assert len(states) <= CAP
        expected_levels.append(sorted(states))
        edge_count += len(edges)
    assert query['levels'] == [[list(state) for state in level] for level in expected_levels]
    depth = source_width // 2
    center_width = target_width - 2*depth
    wanted = [target_value >> depth & ((1 << center_width) - 1), center_width]
    centers = [[list(state), central, query_center(gap, state, source_width % 2, central)]
               for state in sorted(states) for central in range(1 << (source_width % 2))]
    assert centers == query['centers']
    accepted = any(row[2] == wanted for row in centers)
    assert query['accepted'] is accepted
    witnesses = [tuple(row) for row in query['witnesses']]
    assert witnesses == sorted(set(witnesses)) and bool(witnesses) == accepted
    for value, width in witnesses:
        assert width == source_width and 0 <= value < 1 << width
        assert direct_query(gap, value, width) == [target_value, target_width]
    return {'gap': gap, 'output': query['output'], 'accepted': accepted,
            'frontier_sizes': [len(level) for level in expected_levels],
            'input_labelled_edges_checked': edge_count, 'final_centers_checked': len(centers),
            'witnesses_checked': len(witnesses)}


def determinize_reference(nfa, accepting, initial, cap=CAP):
    """BFS subset construction; reject before adding the (cap+1)-st subset."""
    states, index, rows, terminals = [initial], {initial: 0}, [], []
    for subset in states:
        if subset & accepting:
            terminals.append(len(rows))
        row = []
        for symbol in range(7):
            target = nfa_step(nfa, subset, symbol)
            if not target:
                row.append(-1)
                continue
            if target not in index:
                if len(states) == cap:
                    return None, {'status': 'subset_state_cap', 'product_states': len(nfa),
                                  'subset_states': len(states), 'complete': False}
                index[target] = len(states)
                states.append(target)
            row.append(index[target])
        rows.append(row)
    return {'rows': rows, 'accepting': terminals, 'start': 0}, None


def minimize_reference(dfa):
    """Complete-DFA refinement followed by removal of its rejecting class."""
    rows, accepting = dfa['rows'], set(dfa['accepting'])
    dead = len(rows)
    transitions = [[dead if x < 0 else x for x in row] for row in rows] + [[dead]*7]
    colors = [int(i in accepting) for i in range(dead + 1)]
    while True:
        groups = {}
        following = []
        for state, row in enumerate(transitions):
            key = (colors[state], *(colors[target] for target in row))
            if key not in groups:
                groups[key] = len(groups)
            following.append(groups[key])
        if len(groups) == len(set(colors)):
            colors = following
            break
        colors = following
    dead_class = colors[dead]
    classes = sorted(set(colors) - {dead_class})
    index = {part: i for i, part in enumerate(classes)}
    result = [None]*len(classes)
    for state, row in enumerate(transitions):
        if colors[state] != dead_class:
            result[index[colors[state]]] = [index[colors[target]] if colors[target] != dead_class else -1 for target in row]
    return {'rows': result, 'accepting': sorted({index[colors[state]] for state in accepting}),
            'start': index[colors[dfa['start']]]}


def verify_diagnostic(previous, diagnostic):
    nfa, accepting, initial = image_nfa(previous, 'L', 0)
    dfa, failure = determinize_reference(nfa, accepting, initial)
    assert failure is None
    minimized = minimize_reference(dfa)
    first = {'nfa': len(nfa), 'subset': len(dfa['rows']), 'minimal': len(minimized['rows'])}
    assert diagnostic['first_wait_L0'] == first == {'nfa': 1023, 'subset': 85836, 'minimal': 6895}
    nfa, accepting, initial = image_nfa(minimized, 'P', 1)
    assert len(nfa) <= CAP
    _, failure = determinize_reference(nfa, accepting, initial)
    assert diagnostic['first_wait_P1'] == failure
    assert failure['status'] == 'subset_state_cap' and failure['subset_states'] == CAP and not failure['complete']
    return {'first_wait_L0': first, 'first_wait_P1': failure, 'cap_reproduced_independently': True}


def reverse_integer(value):
    result = 0
    while value:
        result = 2*result + value % 2
        value //= 2
    return result


def whole_middle(value, width, low, high):
    return (high << (width + 7)) + (value << 7) + low


def whole_step(number, target, expected_growth):
    old_width = number.bit_length()
    following = number + reverse_integer(number)
    width = following.bit_length()
    assert width - old_width == expected_growth
    assert (following % 128, following >> (width - 7)) == target
    return following, [(following >> 7) % (1 << (width - 14)), width - 14]


def normalization(value, width):
    digits = unpack(value, width)
    removed = 0
    while len(digits) >= 2 and digits[0] == 0 and digits[-1] == 1:
        digits = digits[1:-1]
        removed += 1
    return [integer(digits), len(digits), removed]


def full_wait(value, width):
    number = whole_middle(value, width, 0, 95)
    number, _ = whole_step(number, (125, 96), 0)
    _, result = whole_step(number, (0, 95), 1)
    return result


def verify_counterexample(certificate):
    assert certificate['counterexample_input'] == [2068541, 21]
    number = whole_middle(2068541, 21, 32, 95)
    initial_path = []
    for target, growth in (((29, 98), 0), ((64, 95), 1), ((61, 97), 0), ((0, 95), 1)):
        number, middle = whole_step(number, target, growth)
        initial_path.append(middle)
    assert middle == certificate['counterexample_waiting_middle'] == [5029793, 23]
    assert direct_query(0, 2068541, 21) == middle
    trace = certificate['waiting_trace']
    assert trace['status'] == 'proved_infinite_wait' and trace['cycle_start'] == 5
    expected, seen, repeated = [], {}, None
    value, width = middle
    for step in range(257):
        normalized = normalization(value, width)
        expected.append({'step': step, 'middle': [value, width], 'normalized': normalized})
        key = tuple(normalized[:2])
        if key in seen:
            repeated = seen[key]
            break
        seen[key] = step
        value, width = full_wait(value, width)
    assert trace['trace'] == expected and repeated == 5 and len(expected) == 8
    assert expected[4]['middle'] == [120842372, 27]
    assert expected[4]['normalized'][2] == 2
    stripped = []
    value, width = expected[4]['middle']
    for _ in range(3):
        stripped.append([value, width])
        if len(stripped) < 3:
            digits = unpack(value, width)
            assert digits[0] == 0 and digits[-1] == 1
            value, width = integer(digits[1:-1]), width - 2
    assert certificate['stripped_four_wait_outputs'] == stripped
    # None of the normalized stripping choices is in the old fixed cycle K0.
    assert all(pair not in ([5, 3], [13, 4]) for pair in stripped)
    assert normalization(*stripped[-1])[2] == 0
    core_a, core_b = [12448819, 24], [5043233, 23]
    output_a = full_wait(*core_a)
    assert normalization(*output_a) == core_b + [1]
    output_b = full_wait(*core_b)
    assert output_b == core_a
    return {'full_integer_prefix_additions': 4, 'full_integer_waiting_additions': 14,
            'cycle_control_additions': 4, 'prefix_middle_trace': initial_path,
            'four_wait_output': expected[4]['middle'], 'exact_padding_pairs': 2,
            'normalized_cycle': [core_a, core_b], 'normalized_cycle_start': 5,
            'cycle_padding_increase_per_two_waits': 1}


def validate(certificate, check_hashes=True, check_diagnostic=True):
    assert certificate['schema'] == 'binary-output-language-v1'
    assert certificate['alphabet'] == {'pairs': [0, 1, 2, 3], 'empty_center': 4, 'zero_center': 5, 'one_center': 6}
    assert certificate['four_phase_candidate_disproved'] is True
    assert certificate['all_gap_padding_disproved'] is False
    assert certificate['fixed_cycle_family_is_new_asserted'] is False
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT / CHECKPOINT).read_text()))
    assert preserved == 864
    if check_hashes:
        for path, expected in certificate['source_hashes'].items():
            assert digest(path) == expected, path
    assert [(row['operation'], row['alpha']) for row in certificate['stages']] == [('L', 1), ('F', 0), ('L', 1), ('P', 1)]
    previous, images = UNIVERSAL, []
    for stage in certificate['stages']:
        images.append(verify_image_stage(previous, stage))
        previous = stage['automaton']
    assert [row['minimal_dfa_states'] for row in images] == [5, 47, 107, 429]
    assert len(certificate['queries']) == 14
    expected_queries = [(0, [5029793, 23], True), (0, [5, 3], True)]
    expected_queries += [(gap, output, False) for output in certificate['stripped_four_wait_outputs'] for gap in range(4)]
    assert [(row['gap'], row['output'], row['accepted']) for row in certificate['queries']] == expected_queries
    queries = [verify_query(row) for row in certificate['queries']]
    counterexample = verify_counterexample(certificate)
    diagnostic = verify_diagnostic(previous, certificate['subset_cap_diagnostic']) if check_diagnostic else {'recomputed': False}
    return {'status': 'passed', 'preserved_non_overview_bindings': preserved,
            'imports_owner_arithmetic': False, 'exact_image_equivalences': images,
            'output_constrained_queries': queries, 'counterexample': counterexample,
            'subset_cap_diagnostic': diagnostic, 'four_phase_candidate_disproved': True,
            'all_gap_padding_disproved': False,
            'infinite_wait_proof_prerequisite': 'Frozen exact E-padding commutation, plus the verified normalized two-cycle'}


def main():
    path = ROOT / 'results/binary_output_language_certificate.json.gz'
    result = validate(json.loads(gzip.decompress(path.read_bytes())))
    result['certificate_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / 'results/binary_output_language_validation.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
