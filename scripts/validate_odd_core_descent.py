"""Independent column-language and width-descent validation for bases three and five."""
from collections import defaultdict, Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_plateau_backward_languages import equivalent
from scripts.validate_plateau_boundary_termination import (
    boundary_targets, image_prefix, digits, value_of, add_columns,
)
from scripts.validate_binary_flexible_returns import check_components
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/plateau_checkpoint_verification.json'
CHECKPOINT_SHA = '02f3b767c711ae1482ba1a0ce43af31790eada37f6c5661e9b915362bc3b93df'


def equivalence(nfa, starts, accepting, claimed, alphabet):
    rows, accept, root = claimed['rows'], set(claimed['accepting']), claimed['start']
    assert rows and 0 <= root < len(rows)
    assert all(len(row) == alphabet and all(type(t) is int and -1 <= t < len(rows) for t in row) for row in rows)
    assert accept <= set(range(len(rows)))
    initial = frozenset(starts), root
    queue, seen = [initial], {initial}
    edges = 0
    for subset, q in queue:
        assert bool(subset & accepting) == (q in accept)
        for symbol in range(alphabet):
            next_subset = frozenset(t for s in subset for t in nfa[s].get(symbol, ()))
            target = next_subset, rows[q][symbol] if q >= 0 else -1
            if target not in seen:
                assert len(seen) < 20000
                seen.add(target)
                queue.append(target)
            edges += 1
    return {'product_states': len(seen), 'complete_edges': edges,
            'nonempty_nfa_subsets': len({subset for subset, _ in seen if subset})}


def inverse_add(target, base, operation, increment, first_symbol=None):
    """Recover source sums from output digits, then recover both input digits."""
    old, accept, root = target['rows'], set(target['accepting']), target['start']
    rows, labels, ids = [defaultdict(set)], [], {}
    def state(key):
        if key not in ids:
            ids[key] = len(rows)
            rows.append(defaultdict(set))
            labels.append(key)
        return ids[key]
    start = state((root, increment, int(operation == 'L'), first_symbol is not None))
    for q, incoming, outgoing, first in labels:
        source = ids[q, incoming, outgoing, first]
        for out_symbol in range(base*base):
            q_next = old[q][out_symbol]
            if q_next < 0:
                continue
            low, high = out_symbol % base, out_symbol // base
            for low_outgoing in (0, 1):
                pair_sum = low+base*low_outgoing-incoming
                high_incoming = high+base*outgoing-pair_sum
                if high_incoming not in (0, 1):
                    continue
                for x in range(base):
                    y = pair_sum-x
                    if not 0 <= y < base:
                        continue
                    symbol = x+base*y
                    if first and symbol != first_symbol:
                        continue
                    rows[source][symbol].add(state((q_next, low_outgoing, high_incoming, False)))
        if first:
            continue
        for width in (0, 1):
            for center in range(base) if width else (0,):
                summed = 2*center+incoming
                if summed // base**width != outgoing:
                    continue
                output_symbol = base*base if not width else base*base+1+summed % base
                input_symbol = base*base if not width else base*base+1+center
                if old[q][output_symbol] in accept:
                    rows[source][input_symbol].add(0)
    return rows, {start}, {0}


def inverse_prepend_zero(target, base):
    old, accept, root = target['rows'], set(target['accepting']), target['start']
    labels, ids, rows = [(root, 0)], {(root, 0): 1}, [defaultdict(set), defaultdict(set)]
    for q, pending in labels:
        source = ids[q, pending]
        for low in range(base):
            out_state = old[q][low+base*pending]
            if out_state < 0:
                continue
            for high in range(base):
                key = out_state, high
                if key not in ids:
                    ids[key] = len(rows)
                    rows.append(defaultdict(set))
                    labels.append(key)
                rows[source][low+base*high].add(ids[key])
        if old[q][base*base+1+pending] in accept:
            rows[source][base*base].add(0)
        for center in range(base):
            mid = old[q][center+base*pending]
            if mid >= 0 and old[mid][base*base] in accept:
                rows[source][base*base+1+center].add(0)
    return rows, {1}, {0}


def feed(dfa, word):
    q = dfa['start']
    for symbol in word:
        q = dfa['rows'][q][symbol]
        if q < 0:
            return False
    return q in dfa['accepting']


def encoded_complement(value, width, base):
    word = [base-1-x for x in digits(value, width, base)]
    result = [word[i]+base*word[-1-i] for i in range(width//2)]
    return result+[base*base+1+word[width//2] if width % 2 else base*base]


def raw_core(value, width, base):
    """Independent direct integer definition, without a producer import."""
    rev = value_of(digits(value, width, base)[::-1], base)
    bound = base**width
    z = value+base*rev+base-1-bound
    if not 0 <= z < base*bound:
        return None
    image = z+value_of(digits(z, width+1, base)[::-1], base)+1
    if image >= base*bound:
        return None
    return image, width+1


def normalize(value, width, base):
    removed = 0
    while width >= 2 and value % base == 0 and value // base**(width-1) == base-1:
        value = (value-(base-1)*base**(width-1))//base
        width -= 2
        removed += 1
    return value, width, removed


def unsafe(base, guards):
    rows, tail, final = [], guards, guards+1
    for depth in range(guards):
        row = [tail]*(base*base)+[final]*(base+1)
        row[base-1] = depth+1 if depth+1 < guards else -1
        rows.append(row)
    return {'rows': rows+[[tail]*(base*base)+[final]*(base+1), [-1]*(base*base+base+1)],
            'accepting': [final], 'start': 0}


def exact_five_target(base):
    rows = []
    for i in range(5):
        row = [-1]*(base*base+base+1)
        row[base-1] = i+1
        rows.append(row)
    row = [-1]*(base*base+base+1)
    for h in range(base):
        row[base-2+base*h] = 6
    row[base*base+1+base-2] = 7
    return {'rows': rows+[row, [6]*(base*base)+[7]*(base+1), [-1]*(base*base+base+1)],
            'accepting': [7], 'start': 0}


def filtered_endpoint_nfa(dfa, base, low, highs):
    rows = [defaultdict(set) for _ in range(len(dfa['rows'])+1)]
    for q, row in enumerate(dfa['rows']):
        for symbol, target in enumerate(row):
            if target >= 0:
                rows[q][symbol].add(target)
    start = len(rows)-1
    allowed = [low+base*h for h in highs]
    if low in highs:
        allowed.append(base*base+1+low)
    for symbol in allowed:
        target = dfa['rows'][dfa['start']][symbol]
        if target >= 0:
            rows[start][symbol].add(target)
    return rows, {start}, set(dfa['accepting'])


EXPECTED_BATCHES = ((3, 'fewer_guards', 3, [2, 1]),
    (3, 'fewer_guards', 5, [2, 1, 1]), (3, 'fewer_guards', 6, [2, 1, 1, 1, 1]),
    (5, 'fewer_guards', 3, [3, 2]), (5, 'fewer_guards', 5, [3, 2, 1, 1, 1]),
    (5, 'exact_five_then_one', 5, [3, 2, 1, 1]),
    (3, 'image_endpoint_two_guards', 2, [2]), (5, 'image_endpoint_two_guards', 2, [3]))


def verify_guards(batch, expected):
    base, kind, guards, itinerary = expected
    assert (batch['base'], batch['kind'], batch['guards'], batch['reverse_source_itinerary']) == expected
    assert batch['target'] == (exact_five_target(base) if kind == 'exact_five_then_one' else unsafe(base, guards))
    assert len(batch['stages']) == len(itinerary)
    target, summaries, checks = batch['target'], [], 0
    for last, stage in zip(itinerary, batch['stages']):
        assert stage['original_last_digit'] == last
        lower = stage['lower_inverse']
        nfa = inverse_add(target, base, 'L', 0)
        assert lower['counts'][0] == len(nfa[0])
        summary = [equivalence(*nfa, lower['automaton'], base*base+base+1)]
        assert lower['counts'][1:] == [summary[-1]['nonempty_nfa_subsets'], len(lower['automaton']['rows'])]
        upper = stage['upper_inverse']
        assert upper['first_symbol'] == base-1-last
        nfa = inverse_add(lower['automaton'], base, 'Z', 1, base-1-last)
        assert upper['counts'][0] == len(nfa[0])
        summary.append(equivalence(*nfa, upper['automaton'], base*base+base+1))
        assert upper['counts'][1:] == [summary[-1]['nonempty_nfa_subsets'], len(upper['automaton']['rows'])]
        head = stage['prepend_zero_inverse']
        nfa = inverse_prepend_zero(upper['automaton'], base)
        assert head['unminimized_states'] == len(nfa[0])
        summary.append(equivalence(*nfa, head['automaton'], base*base+base+1))
        # Compare the complete compiled core step against the original integer map.
        for width in range(6 if base == 3 else 5):
            for value in range(base**width):
                result = raw_core(value, width, base)
                actual = result is not None and width > 0 and value % base == last and feed(target, encoded_complement(*result, base))
                assert feed(head['automaton'], encoded_complement(value, width, base)) == actual
                checks += 1
        summaries.append(summary)
        target = head['automaton']
    if kind == 'image_endpoint_two_guards':
        q = (base+1)//2
        nfa = filtered_endpoint_nfa(target, base, base-1-q, (base-1-q, base-q))
        equivalence(*nfa, batch['endpoint_filtered'], base*base+base+1)
        target = batch['endpoint_filtered']
    else:
        assert batch['endpoint_filtered'] is None
    assert not target['accepting'] and batch['final_language_empty'] is True
    return {'base': base, 'kind': kind, 'guards': guards, 'complete_inverse_equivalences': summaries,
            'integer_core_language_checks': checks}


def complete_complement(dfa):
    rows, accept = dfa['rows'], set(dfa['accepting'])
    dead = len(rows)
    return {'rows': [[dead if t < 0 else t for t in row] for row in rows]+[[dead]*len(rows[0])],
            'accepting': sorted(set(range(dead+1))-accept), 'start': dfa['start']}


def plateau_short_inputs(base, maximum_width):
    count, maximum = 0, 0
    for width in range(maximum_width+1):
        for value in range(base**width):
            word, steps = digits(value, width, base), 0
            while True:
                first, carry = add_columns(word, word[::-1], 1, base)
                if carry:
                    break
                second, carry = add_columns(first, first[::-1], 0, base)
                word = second+[carry]
                steps += 1
                assert steps <= 9 if base == 3 else steps <= 8
            maximum = max(maximum, steps)
            count += 1
    return {'inputs': count, 'maximum_successful_plateaus': maximum}


def verify_plateau(batch):
    base = batch['base']
    assert base in (3, 5) and batch['candidate_cap'] == 1000
    image = batch['radial_output_superset']
    assert len(image['rows']) == (37 if base == 3 else 67)
    target = complete_complement(image)
    assert batch['radial_complement'] == target
    assert len(batch['radial_backward_stages']) == 2
    for stage, (operation, alpha) in zip(batch['radial_backward_stages'], (('F', 0), ('Z', 1))):
        assert (stage['operation'], stage['alpha']) == (operation, alpha)
        equivalent(target, stage['automaton'], base, operation, alpha)
        target = stage['automaton']
    assert not target['accepting']
    radius_limit = 5 if base == 3 else 3
    assert len(batch['layers']) == radius_limit
    previous, parent_edges, counts = [(0, 0)], {((0, 0), (0, 0))}, []
    for radius, layer in enumerate(batch['layers'], 1):
        assert layer['width'] == radius
        modulus = base**(radius-1)
        def allowed(state):
            q = image['start']
            for low, high in zip(digits(state[0], radius, base), digits(state[1], radius, base)[::-1]):
                q = image['rows'][q][low+high]
                if q < 0:
                    return False
            return image_prefix(state, radius, base)
        states = sorted((low+x*modulus, high*base+y) for low, high in previous
                        for x in range(base) for y in range(base) if allowed((low+x*modulus, high*base+y)))
        assert [list(s) for s in states] == layer['states'] and len(states) <= 1000
        index = {state: i for i, state in enumerate(states)}
        edges = {(i, index[t]) for i, source in enumerate(states) for t in boundary_targets(source, radius, base)
                 if t in index and ((source[0] % modulus, source[1]//base), (t[0] % modulus, t[1]//base)) in parent_edges}
        assert sorted(edges) == [tuple(e) for e in layer['edges']]
        _, internal, _ = check_components(states, edges, layer)
        counts.append([radius, len(states), len(edges), len(layer['retained_indices'])])
        if radius == radius_limit-1:
            assert len(layer['retained_indices']) == 1
            assert all(len(part) == 1 for part in layer['components'])
            assert internal == {(layer['retained_indices'][0], layer['retained_indices'][0])}
            previous = [states[i] for i in layer['retained_indices']]
            parent_edges = {(states[a], states[b]) for a, b in internal}
        else:
            previous, parent_edges = states, {(states[a], states[b]) for a, b in edges}
    assert not batch['layers'][-1]['edges']
    bound = batch['layers'][-2]['maximum_component_rank']
    assert bound == batch['wide_image_step_bound'] == (8 if base == 3 else 7)
    assert batch['wide_image_minimum_width'] == 2*radius_limit+1
    assert batch['arbitrary_input_minimum_width'] == 2*radius_limit
    assert batch['all_width_plateau_bound'] == bound+1
    short = plateau_short_inputs(base, 2*radius_limit-1)
    assert short['maximum_successful_plateaus'] < bound+1
    return {'base': base, 'graph_counts': counts, 'all_width_plateau_bound': bound+1,
            'short_input_replay': short}


def integer_lifetimes():
    profiles = []
    for base, maximum_width, coefficient in ((3, 8, 11), (5, 6, 13)):
        histogram, inputs, maximum = Counter(), 0, 0
        for width in range(maximum_width+1):
            for initial in range(base**width):
                value, size, _ = normalize(initial, width, base)
                steps = 0
                while True:
                    result = raw_core(value, size, base)
                    if result is None:
                        break
                    value, size, _ = normalize(*result, base)
                    steps += 1
                    assert size > 0 and steps <= coefficient*(width+1)
                histogram[steps] += 1
                maximum = max(maximum, steps)
                inputs += 1
        profiles.append({'base': base, 'maximum_initial_width': maximum_width, 'inputs': inputs,
                         'maximum_successful_steps': maximum, 'lifetime_histogram': dict(sorted(histogram.items()))})
    controls = []
    for base, value, width, length, expected in ((3, 61279, 11, 2, (7, 3)), (5, 79171, 8, 3, (491, 5))):
        trace = [[value, width]]
        for _ in range(length):
            result = raw_core(value, width, base)
            assert result is not None
            value, width, removed = normalize(*result, base)
            trace.append([value, width, removed])
        assert (value, width) == expected and value % base == 1
        controls.append({'base': base, 'trace': trace})
    return profiles, controls


def descent_arithmetic():
    records = []
    for k in range(10):
        guards = 3 if k == 0 else 5 if k <= 2 else 6
        steps = k+2
        change = steps-2*guards
        assert change < 0 and steps <= 11
        records.append({'base': 3, 'plateau_steps': k, 'guards': guards,
                        'block_steps': steps, 'maximum_width_change': change})
    for k in range(9):
        guards = 3 if k <= 1 else 5
        if k <= 6:
            steps, change = k+3, k+3-2*guards
            assert change < 0
            records.append({'base': 5, 'plateau_steps': k, 'guards': guards,
                            'block_steps': steps, 'maximum_width_change': change})
        else:
            for next_digit, guards, extra_steps, extra_change in ((1, 6, 0, 0), (2, 5, 2, -2), (3, 5, 1, -3)):
                steps, change = k+3+extra_steps, k+3-2*guards+extra_change
                assert steps <= 13 and change < 0
                records.append({'base': 5, 'plateau_steps': k, 'first_absorption_output_last': next_digit,
                                'guards': guards, 'block_steps': steps, 'maximum_width_change': change})
    assert max(r['block_steps'] for r in records if r['base'] == 3) == 11
    assert max(r['block_steps'] for r in records if r['base'] == 5) == 13
    return {'completed_blocks': records, 'terminal_unfinished_success_bounds': {'3': 10, '5': 12},
            'image_lifetime_formula': 'K*(image_width-1)+(K-1)=K*image_width-1',
            'arbitrary_input_formula': '1+K*(initial_width+1)-1=K*(initial_width+1)'}


def validate(data, check_hashes=True):
    assert data['schema'] == 'odd-core-descent-v1' and data['state_cap'] == 20000
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 1003
    if check_hashes:
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    assert data['normalized_core_termination_bases'] == [3, 5]
    assert data['successful_step_bounds'] == {'3': '11*(initial_width+1)', '5': '13*(initial_width+1)'}
    assert data['ordinary_reverse_add_termination_asserted'] is False
    assert data['new_ordinary_lychrel_family_asserted'] is False
    assert [b['base'] for b in data['plateau_batches']] == [3, 5]
    plateau = [verify_plateau(batch) for batch in data['plateau_batches']]
    assert len(data['guard_batches']) == len(EXPECTED_BATCHES)
    guards = [verify_guards(batch, expected) for batch, expected in zip(data['guard_batches'], EXPECTED_BATCHES)]
    profiles, controls = integer_lifetimes()
    return {'status': 'odd_core_descent_independently_verified', 'preserved_non_overview_bindings': preserved,
            'plateau_bounds': plateau, 'guard_implications': guards, 'finite_lifetime_controls': profiles,
            'return_to_one_witnesses': controls, 'descent_arithmetic': descent_arithmetic(),
            'all_width_core_termination_bases': [3, 5],
            'successful_step_bound_coefficients': {'3': 11, '5': 13},
            'ordinary_reverse_add_termination_asserted': False, 'imports_new_producer_arithmetic': False}


def main():
    name = 'results/odd_core_descent_certificate.json.gz'
    result = validate(json.loads(gzip.decompress((ROOT/name).read_bytes())))
    result.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/odd_core_descent_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'preserved': result['preserved_non_overview_bindings'],
                      'finite_inputs': sum(p['inputs'] for p in result['finite_lifetime_controls'])}))

if __name__ == '__main__':
    main()
