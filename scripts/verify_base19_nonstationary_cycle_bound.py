#!/usr/bin/env python3
"""Exact base-19 four-cycle bounds and actual finite witnesses.

The proof certificate is a complete free-tail radius-five graph, checked
against independent raw columns, plus exhaustive finite-center boundary
profiles. No SMT solver, orbit census, or stationary-root cycle is used.
"""
from collections import Counter, deque
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import struct

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = 'scripts/verify_base19_nonstationary_cycle_bound.py'
NOTE = 'docs/base19-nonstationary-cycle-bound.md'
REPORT = 'results/base19_nonstationary_cycle_bound.json'
BASE, ALPHABET = 19, 37
CYCLE = (24, 25, 27, 32)
PHASE_SIZE = ALPHABET**3
CONSTANTS = (0, 54, 9, 63)


def wrap(pair, inner):
    answer = 0
    for alpha in (0, 1):
        gamma, low = divmod(pair+alpha, BASE)
        epsilon, high = divmod(pair+((inner >> (3*gamma)) & 1), BASE)
        total = low+high
        answer |= epsilon << (3*alpha)
        for beta in (0, 1):
            delta = (total+beta)//BASE
            eta = (total+((inner >> (3*gamma+1+delta)) & 1))//BASE
            answer |= eta << (3*alpha+1+beta)
    return answer


WRAP = [[wrap(pair, inner) for inner in range(64)] for pair in range(ALPHABET)]


def summary_outputs(word):
    result = set()
    for phi in CONSTANTS:
        suffix = [0]*6
        suffix[5] = phi
        for j in range(4, -1, -1):
            suffix[j] = WRAP[word[j]][suffix[j+1]]
        if suffix[0] & 1:
            continue
        alpha, beta, pending = 0, 1, (suffix[0] >> 2) & 1
        output = []
        for j, pair in enumerate(word):
            inner = suffix[j+1]
            gamma, low = divmod(pair+alpha, BASE)
            high = (pair+((inner >> (3*gamma)) & 1)) % BASE
            total = low+high
            delta, low_output = divmod(total+beta, BASE)
            high_output = (total+((inner >> (3*gamma+1+delta)) & 1)) % BASE
            output.append(low_output+pending)
            alpha, beta, pending = gamma, delta, high_output
        result.add(tuple(output))
    return result


def raw_outputs(word):
    """Direct unrestricted columns; no summary table or wrapping equation."""
    states = {((0, 0, 1, f, f), ()) for f in (0, 1)}
    for pair in word:
        following = set()
        for (a, d, e, f, pending), prefix in states:
            A, low = divmod(pair+a, BASE)
            for D in (0, 1):
                high = pair+D-BASE*d
                if not 0 <= high < BASE:
                    continue
                E, low_output = divmod(low+high+e, BASE)
                for F in (0, 1):
                    high_output = low+high+F-BASE*f
                    if 0 <= high_output < BASE:
                        following.add(((A, D, E, F, high_output),
                                       prefix+(low_output+pending,)))
        states = following
    return {word for _, word in states}


def decode(index):
    phase, rest = divmod(index, PHASE_SIZE)
    third, rest = divmod(rest, ALPHABET**2)
    fourth, fifth = divmod(rest, ALPHABET)
    return (16, CYCLE[phase], third, fourth, fifth)


def graph_certificate():
    count = 4*PHASE_SIZE
    graph, reverse_graph = [None]*count, [[] for _ in range(count)]
    digest = sha256()
    for phase in range(4):
        after = (phase+1) % 4
        for third, fourth, fifth in product(range(ALPHABET), repeat=3):
            source = phase*PHASE_SIZE+third*ALPHABET**2+fourth*ALPHABET+fifth
            word = (16, CYCLE[phase], third, fourth, fifth)
            outputs = summary_outputs(word)
            assert outputs == raw_outputs(word)
            graph[source] = sorted({after*PHASE_SIZE+w[2]*ALPHABET**2+w[3]*ALPHABET+w[4]
                                    for w in outputs if w[:2] == (16, CYCLE[after])})
            for target in graph[source]:
                reverse_graph[target].append(source)
                digest.update(struct.pack('<II', source, target))
    degrees = list(map(len, graph))
    ranks = [0]*count
    queue = deque(i for i, degree in enumerate(degrees) if degree == 0)
    processed = 0
    while queue:
        target = queue.popleft()
        processed += 1
        for source in reverse_graph[target]:
            ranks[source] = max(ranks[source], ranks[target]+1)
            degrees[source] -= 1
            if degrees[source] == 0:
                queue.append(source)
    assert processed == count
    # Independently inspect the complete rank certificate after elimination.
    for source, targets in enumerate(graph):
        assert ranks[source] == (1+max(ranks[t] for t in targets) if targets else 0)
        assert all(ranks[source] > ranks[t] for t in targets)
    maximums, paths = [], []
    for phase in range(4):
        source = max(range(phase*PHASE_SIZE, (phase+1)*PHASE_SIZE), key=ranks.__getitem__)
        maximums.append(ranks[source])
        path = [source]
        while graph[source]:
            source = max(graph[source], key=ranks.__getitem__)
            path.append(source)
        paths.append([decode(v) for v in path])
    assert maximums == [13, 12, 11, 10]
    assert sum(map(len, graph)) == 210826
    return {'radius': 5, 'genuine_pair_source_width_threshold': 10,
            'phase_order': CYCLE, 'vertex_count': count,
            'edge_count': sum(map(len, graph)), 'vertices_eliminated': processed,
            'independent_raw_output_set_comparisons': count,
            'canonical_edges_sha256_le32_pairs': digest.hexdigest(),
            'rank_encoding': 'phase*37^3+third*37^2+fourth*37+fifth; rank counts edges',
            'ranks': ranks, 'maximum_edges_by_phase': maximums,
            'rank_histogram': dict(sorted(Counter(ranks).items())),
            'maximum_necessary_paths_by_phase': paths,
            'maximum_paths_asserted_temporally_realizable': False}


def reversal(value, width):
    output = 0
    for _ in range(width):
        value, digit = divmod(value, BASE)
        output = BASE*output+digit
    assert value == 0
    return output


def digits(value, width):
    output = []
    for _ in range(width):
        value, digit = divmod(value, BASE)
        output.append(digit)
    assert value == 0
    return output


def value_of(word):
    return sum(digit*BASE**i for i, digit in enumerate(word))


def integer_q(value, width):
    first = value+reversal(value, width)
    assert first < BASE**width
    return first+reversal(first, width)+1, width+1


def columns_q(word):
    first, carry = [], [0]
    for low, high in zip(word, reversed(word)):
        outgoing, digit = divmod(low+high+carry[-1], BASE)
        carry.append(outgoing)
        first.append(digit)
    assert carry[-1] == 0
    second, second_carry = [], [1]
    for low, high in zip(first, reversed(first)):
        outgoing, digit = divmod(low+high+second_carry[-1], BASE)
        second_carry.append(outgoing)
        second.append(digit)
    second.append(second_carry[-1])
    return second, carry, second_carry


def constant_tail_controls():
    records = []
    for expected, word in zip(CONSTANTS, ([0], [0, 10], [1, 18], [18])):
        value, width = value_of(word), len(word)
        actual = 0
        for alpha in (0, 1):
            epsilon, residue = divmod(value+reversal(value, width)+alpha, BASE**width)
            actual |= epsilon << (3*alpha)
            for beta in (0, 1):
                eta = (residue+reversal(residue, width)+beta)//BASE**width
                actual |= eta << (3*alpha+1+beta)
        assert actual == expected
        records.append({'digits_low_first': word, 'packed_summary': actual})
    return records


def cycle_length(word, phase):
    value, width, time = value_of(word), len(word), 0
    while True:
        value, width = integer_q(value, width)
        first_pair = value % BASE + value//BASE**(width-1)
        second_pair = value//BASE % BASE + value//BASE**(width-2) % BASE
        if (first_pair, second_pair) != (16, CYCLE[(phase+time+1) % 4]):
            return time
        time += 1
        # The radius-five bound plus at most six width-increase maps gives 19;
        # this guard merely detects an implementation contradiction.
        assert time <= 19


def boundary_controls():
    rows = []
    for width in range(4, 10):
        for phase, second in enumerate(CYCLE):
            histogram, maximum, maximizer = Counter(), -1, None
            for extra in product(range(ALPHABET), repeat=width//2-2):
                pairs = (16, second)+extra
                low = [min(x, BASE-1) for x in pairs]
                high = [x-y for x, y in zip(pairs, low)]
                for middle in range(BASE) if width % 2 else (None,):
                    word = low+([] if middle is None else [middle])+high[::-1]
                    length = cycle_length(word, phase)
                    histogram[length] += 1
                    if length > maximum:
                        maximum, maximizer = length, word
            assert maximum <= (13, 12, 11, 10)[phase]
            rows.append({'initial_width': width, 'initial_second_pair': second,
                         'radial_profiles': sum(histogram.values()),
                         'maximum_cycle_maps': maximum,
                         'cycle_map_histogram': dict(sorted(histogram.items())),
                         'maximizer_digits_low_first': maximizer})
    assert sum(row['radial_profiles'] for row in rows) == 112560
    return rows


def actual_witnesses():
    starts = ([16, 18, 10, 18, 0, 6, 0],
              [16, 18, 8, 0, 12, 0, 0, 7, 0],
              [16, 18, 18, 18, 17, 0, 6, 9, 0],
              [16, 18, 18, 3, 7, 0, 2, 14, 0])
    rows = []
    for phase, initial in enumerate(starts):
        value, width = value_of(initial), len(initial)
        records, columns, maps = [], 0, 0
        while True:
            word = digits(value, width)
            pairs = [word[i]+word[-1-i] for i in range(width//2)]
            records.append({'time': maps, 'width': width, 'value': value,
                            'digits_low_first': word, 'radial_profile': pairs})
            if pairs[0] != 16:
                break
            following, first_carries, second_carries = columns_q(word)
            next_value, next_width = integer_q(value, width)
            assert following == digits(next_value, next_width)
            records[-1]['outgoing_first_carries'] = first_carries
            records[-1]['outgoing_second_carries'] = second_carries
            columns += 2*width
            value, width = next_value, next_width
            maps += 1
            assert maps <= 20
        length = next((i-1 for i, r in enumerate(records[1:], 1)
                       if r['radial_profile'][:2] != [16, CYCLE[(phase+i) % 4]]), maps)
        assert length == (9, 12, 11, 10)[phase]
        rows.append({'initial_second_pair': CYCLE[phase],
                     'initial_digits_low_first': initial,
                     'consecutive_cycle_maps': length,
                     'complete_four_map_traversals': length//4,
                     'first_head_change_time': maps, 'records': records,
                     'literal_Q_and_column_comparisons': maps,
                     'literal_addition_columns': columns})
    assert rows[1]['complete_four_map_traversals'] == 3
    assert [r['radial_profile'][1] for r in rows[1]['records'][:13]] == [25, 27, 32, 24]*3+[25]
    return rows


def main():
    graph = graph_certificate()
    boundary = boundary_controls()
    witnesses = actual_witnesses()
    sources = (SCRIPT, NOTE, 'docs/critical-prefix-entry-languages.md',
               'docs/odd-persistent-head-second-pair.md',
               'results/odd_persistent_head_second_pair.json')
    report = {'status': 'base19_pure_cycle_bound_verified', 'base': BASE,
              'head': 16, 'cycle_up_to_rotation': CYCLE,
              'all_width_phase_map_upper_bounds': dict(zip(CYCLE, (13, 12, 11, 10))),
              'maximum_complete_four_map_traversals': 3,
              'maximum_traversal_count_attained': True,
              'phase_24_exact_optimum_map_count_asserted': False,
              'constant_tail_controls': constant_tail_controls(),
              'complete_free_tail_graph': graph, 'finite_center_boundary_controls': boundary,
              'finite_center_profiles_checked': sum(r['radial_profiles'] for r in boundary),
              'actual_witnesses': witnesses,
              'literal_witness_Q_maps': sum(r['literal_Q_and_column_comparisons'] for r in witnesses),
              'literal_witness_addition_columns': sum(r['literal_addition_columns'] for r in witnesses),
              'SMT_used_in_proof_or_reproduction': False,
              'arbitrary_nonstationary_cycle_types_excluded': False,
              'infinite_actual_Q_orbit_asserted': False,
              'short_kernel_ancestry_asserted': False,
              'source_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}}
    (ROOT/REPORT).write_text(json.dumps(report, separators=(',', ':'))+'\n')
    print(json.dumps({'status': report['status'], 'vertices': graph['vertex_count'],
                      'edges': graph['edge_count'], 'phase_map_bounds': graph['maximum_edges_by_phase'],
                      'boundary_profiles': report['finite_center_profiles_checked'],
                      'witness_Q_maps': report['literal_witness_Q_maps']}))


if __name__ == '__main__':
    main()
