#!/usr/bin/env python3
"""Bounded critical-prefix languages and an exact base-five delay obstruction.

Regenerates this package only. No old orbit census or certificate is rerun.
All terminal carries are allowed in the prefix relation; individual edges
are closed by real finite tails, without asserting temporal compatibility.
"""
from collections import defaultdict, deque
from functools import lru_cache
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import root_cycle
from lychrelf.center_carry_summary import exterior_q, summary_from_digits
from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.odd_auxiliary_growth import inverse_edges, ROOTS
from lychrelf.odd_finite_entry import clear_language_caches

REPORT = ROOT/'results/critical_prefix_entry_languages.json'
SOURCES = ['scripts/explore_critical_prefix_entry_languages.py',
           'docs/critical-prefix-entry-languages.md',
           'lychrelf/critical_odd_growth.py', 'lychrelf/odd_auxiliary_growth.py',
           'lychrelf/auxiliary_stationary_rays.py',
           'lychrelf/center_carry_summary.py']


def tail_words(base):
    return {(0, 0): (0,), (0, 1): (0, base//2+1),
            (1, 0): (1, base-1), (1, 1): (base-1,)}


def reverse(value, width, base):
    answer = 0
    for _ in range(width):
        value, x = divmod(value, base)
        answer = answer*base+x
    assert value == 0
    return answer


def digits(value, width, base):
    answer = []
    for _ in range(width):
        value, x = divmod(value, base)
        answer.append(x)
    assert value == 0
    return answer


def integer_phi(word, base):
    width = len(word)
    value = sum(x*base**i for i, x in enumerate(word))
    out = []
    for alpha in (0, 1):
        epsilon, v = divmod(value+reverse(value, width, base)+alpha, base**width)
        u = v+reverse(v, width, base)
        out.extend((epsilon, u//base**width, (u+1)//base**width))
    return tuple(out)


def source_word(pairs, tail, base):
    low = [min(x, base-1) for x in pairs]
    high = [x-y for x, y in zip(pairs, low)]
    return low+list(tail)+high[::-1]


def integer_edge(pairs, tail, base, save=False):
    word = source_word(pairs, tail, base)
    n = len(word)
    value = sum(x*base**i for i, x in enumerate(word))
    first = value+reverse(value, n, base)
    if first >= base**n:
        return None
    output = first+reverse(first, n, base)+1
    outword = digits(output, n+1, base)
    result = tuple(outword[j]+outword[-1-j] for j in range(len(pairs)))
    if not save:
        return result
    firstword = digits(first, n, base)
    c, h = [0], [1]
    secondword = []
    for j in range(n):
        cc, u = divmod(word[j]+word[n-1-j]+c[-1], base)
        assert u == firstword[j]
        c.append(cc)
        hh, v = divmod(firstword[j]+firstword[n-1-j]+h[-1], base)
        h.append(hh)
        secondword.append(v)
    assert secondword+[h[-1]] == outword
    raw = [(c[j], c[n-j], h[j], h[n-j],
            h[-1] if j == 0 else secondword[n-j])
           for j in range(len(pairs)+1)]
    for j, (x, y) in enumerate(zip(pairs, result)):
        assert (x, raw[j+1]) in inverse_edges(base, raw[j], y)
    return {'source_pairs': pairs, 'output_pairs': result,
            'tail_digits_low_first': tail, 'tail_summary': integer_phi(tail, base),
            'source_digits_low_first': word, 'output_digits_low_first': outword,
            'source_value': value, 'output_value': output,
            'source_width': n, 'output_width': n+1, 'raw_carry_states': raw}


def raw_outputs(pairs, base):
    """Forward column equations, independent of both inverse DAG and Phi API."""
    states = {(q, ()) for q in ROOTS}
    for x in pairs:
        following = set()
        for (a, d, e, f, pending), prefix in states:
            A, u = divmod(x+a, base)
            for D, F in product((0, 1), repeat=2):
                v = x+D-base*d
                if not 0 <= v < base:
                    continue
                E, low = divmod(u+v+e, base)
                new_pending = u+v+F-base*f
                if 0 <= new_pending < base:
                    following.add(((A, D, E, F, new_pending), prefix+(low+pending,)))
        states = following
    return {word for _, word in states}


def fixed_language(dag, length):
    base = dag.base
    @lru_cache(None)
    def edges(q):
        a, d, e, f, pending = q
        result = []
        for A, D, E, F in product((0, 1), repeat=4):
            x = -pending-a-D-e+base*(A+d+E)
            u, v = x+a-base*A, x+D-base*d
            low, high = u+v+e-base*E, u+v+F-base*f
            if 0 <= x <= 2*base-2 and all(0 <= z < base for z in (u, v, low, high)):
                target = A, D, E, F, high
                assert (x, target) in inverse_edges(base, q, x)
                result.append((x, target))
        return result
    @lru_cache(None)
    def build(left, states):
        if left == 0:
            return 1
        choices = defaultdict(set)
        for state in states:
            for x, target in edges(state):
                choices[x].add(target)
        return dag.node((x, build(left-1, tuple(sorted(targets))))
                        for x, targets in choices.items())
    return build(length, ROOTS)


def bounded_languages(base, depth=12):
    clear_language_caches()
    walk = root_cycle(base)
    critical = next(i for i, row in enumerate(walk) if row['second_sum'] == base-1)
    pattern = [row['input_symbol'] for row in walk[:critical+2]]
    dag = LanguageDAG(base)
    T = dag.singleton(pattern)
    fixed = fixed_language(dag, len(pattern))
    other = pattern[:-1]+[base-1]
    assert dag.count(fixed) == 2 and dag.contains(fixed, pattern) and dag.contains(fixed, other)
    layers, records, basin = [T], [], 0
    for i in range(1, depth+1):
        pre = dag.preimage(layers[-1])
        layer = dag.difference(pre, T)
        layers.append(layer)
        records.append({'depth': i, 'count': dag.count(layer), 'node_count': dag.size(layer),
                        'stationary_in_previous_preimage': dag.contains(pre, pattern),
                        'neutral_fixed_word_in_layer': dag.contains(layer, other),
                        'overlap_with_previous_avoiding_union':
                            dag.count(dag.difference(layer, dag.difference(layer, basin)))})
        basin = dag.union(basin, layer)
    core_roots, core_counts = [], []
    if base in (147, 515):
        current = basin
        while current:
            pre = dag.preimage(current)
            current = dag.difference(current, dag.difference(current, pre))
            core_roots.append(current)
            core_counts.append(dag.count(current))
            assert len(core_roots) <= depth
        assert len(core_roots) == depth
        assert all(r['overlap_with_previous_avoiding_union'] == 0 for r in records)
    assert not any(r['neutral_fixed_word_in_layer'] for r in records)
    assert not any(r['stationary_in_previous_preimage'] for r in records[1:])
    nodes, remap = dag.export(layers+[basin, fixed]+core_roots)
    return {'base': base, 'stationary_period': len(walk), 'first_critical_index': critical,
            'target_pair_count': len(pattern), 'target': pattern,
            'non_target_fixed_word': other, 'fixed_language_count': 2,
            'depth_cap': depth, 'layers': records,
            'avoiding_union_count': dag.count(basin), 'core_counts': core_counts,
            'nodes': nodes, 'avoiding_roots': [remap[x] for x in layers],
            'union_root': remap[basin], 'fixed_root': remap[fixed],
            'core_roots': [remap[x] for x in core_roots]}


def tiny_complete_graph():
    base, p = 5, 3
    target = tuple(row['input_symbol'] for row in root_cycle(base)[:p])
    words = list(product(range(2*base-1), repeat=p))
    index = {w: i for i, w in enumerate(words)}
    graph, reverse_graph, integer_checks = {}, defaultdict(set), 0
    for word in words:
        outputs = {}
        for bits, tail in tail_words(base).items():
            phi = (bits[0], bits[1], bits[1])*2
            result = exterior_q(word, phi, base)
            literal = integer_edge(word, tail, base)
            integer_checks += 1
            assert literal == (result.output_pairs if result.defined else None)
            if literal is not None:
                outputs.setdefault(literal, bits)
        assert set(outputs) == raw_outputs(word, base)
        graph[word] = outputs
        for following in outputs:
            reverse_graph[following].add(word)
    distance, queue = {target: 0}, deque([target])
    while queue:
        word = queue.popleft()
        for previous in reverse_graph[word]:
            if previous not in distance:
                distance[previous] = distance[word]+1
                queue.append(previous)
    core, sizes = set(distance)-{target}, []
    while True:
        following = {word for word in core if set(graph[word]) & core}
        sizes.append(len(following))
        if following == core:
            break
        core = following
    assert len(distance) == 74 and len(core) == 50
    assert set(graph[target]) & set(distance) == {target}
    cycle = [(2, 1, 4), (0, 8, 8), (2, 4, 7), (2, 0, 4), (0, 5, 4)]
    exit_path = [cycle[0], cycle[1], cycle[2], (2, 1, 1), (0, 7, 5),
                 (2, 2, 2), (1, 0, 1), target]
    cycle_tails, exit_tails = [4, 4, 0, 0, 0], [4, 4, 4, 4, 0, 4, 4]
    witnesses = []
    for label, path, tails in [('cycle', cycle+[cycle[0]], cycle_tails),
                               ('exit', exit_path, exit_tails)]:
        for number, (source, output, tail) in enumerate(zip(path, path[1:], tails)):
            witness = integer_edge(source, (tail,), base, save=True)
            assert tuple(witness['output_pairs']) == output
            witness.update({'part': label, 'edge_index': number})
            witnesses.append(witness)
    # Compare all twelve compressed layers with an independently enumerated graph.
    dag = LanguageDAG(base)
    T, language, current = dag.singleton(target), None, {target}
    language = T
    for _ in range(12):
        current = {word for word in words if set(graph[word]) & current}-{target}
        language = dag.difference(dag.preimage(language), T)
        assert len(current) == dag.count(language)
        assert all(dag.contains(language, word) for word in current)
    return {'base': base, 'pair_count': p, 'target': target,
            'vertex_count': len(words), 'edge_count': sum(map(len, graph.values())),
            'integer_edge_or_undefined_checks': integer_checks,
            'raw_forward_relation_checks': len(words),
            'target_basin_count': len(distance), 'maximum_shortest_distance': max(distance.values()),
            'non_target_cycle_core_counts': sizes, 'non_target_cycle_core_count': len(core),
            'target_has_exit_and_return': False,
            'graph_vertices_lexicographic': words,
            'graph_edges': [[index[u], index[v], list(bits)]
                            for u in words for v, bits in sorted(graph[u].items())],
            'target_basin_vertices': sorted(index[x] for x in distance),
            'cycle_core_vertices': sorted(index[x] for x in core),
            'cycle': cycle, 'exit_path': exit_path, 'witnesses': witnesses,
            'arbitrary_necessary_delay_lengths': '5*j+7 for every integer j>=0',
            'single_compatible_temporal_orbit_asserted': False}


def main():
    controls = []
    for base in (5, 51, 147, 515):
        for (d, f), word in tail_words(base).items():
            expected = (d, f, f, d, f, f)
            assert integer_phi(word, base) == summary_from_digits(word, base) == expected
            controls.append({'base': base, 'bits': (d, f), 'word': word, 'summary': expected})
    rows = [bounded_languages(base) for base in (5, 51, 147, 515)]
    tiny = tiny_complete_graph()
    report = {'schema': 'critical-prefix-entry-languages-v1',
              'constant_tail_controls': controls, 'bounded_languages': rows,
              'base_five_complete_graph': tiny,
              'source_sha256': {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in SOURCES},
              'all_odd_bases_finite_entry_rank_asserted': False,
              'short_kernel_critical_crossing_excluded': False,
              'ordinary_lychrel_existence_asserted': False}
    # Complete DAG edges dominate the evidence; compact JSON avoids millions
    # of whitespace bytes without dropping any certificate content.
    REPORT.write_text(json.dumps(report, separators=(',', ':'))+'\n')
    print(json.dumps({'report': str(REPORT.relative_to(ROOT)),
                      'bounded_bases': [r['base'] for r in rows],
                      'depth': 12, 'base_five_edges': tiny['edge_count'],
                      'base_five_basin': tiny['target_basin_count'],
                      'base_five_cycle_core': tiny['non_target_cycle_core_count']}))


if __name__ == '__main__':
    main()
