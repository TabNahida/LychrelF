"""Independently invert long-core edges and compare accepted languages.

This checker imports neither core-automaton generator. It reads their
complete graph artifacts and reconstructs local constraints independently.
"""

import argparse
from collections import Counter, deque
import itertools
import json
from pathlib import Path


def freeze(state):
    return (state[0], *(tuple(part) for part in state[1:]))


def initial(base, radius):
    result = set()
    m = 2 * radius
    for right_bits in itertools.product((0, 1), repeat=2*m):
        for first in range(base):
            low, highs, carries = first, [], []
            for j in range(m):
                cr, dr = right_bits[2*j:2*j+2]
                cl, zl = divmod(low+base-1, base)
                zh = low+cr-1
                dl, low = divmod(zl+zh+1, base)
                high = zl+zh+dr
                if not (0 <= zh < base and 0 <= high < base):
                    break
                highs.append(high)
                carries.extend((cl, cr, dl, dr))
            else:
                if low == 0 and high == base-1:
                    result.add((1, tuple(highs[:-1]), (first,), (), tuple(carries)))
    return result


def inverse_edges(base, radius, state):
    depth, old_highs, lows, old_hq, old_carries = state
    m = 2*radius
    required_low = 0 if depth < radius else lows[0]
    required_high = base-1 if depth < radius else old_hq[0] if radius > 1 else None
    result = set()

    def visit(j, output_low, highs, carries):
        cl, cr, dl, dr = old_carries[4*j:4*j+4]
        for ndl, ndr, ncl, ncr in itertools.product((0, 1), repeat=4):
            zsum = output_low - dl + base*ndl
            high = zsum + ndr - base*dr
            if not 0 <= high < base:
                continue
            if j == m-1 and required_high is not None and high != required_high:
                continue
            numerator = zsum-cl-ncr+base*(ncl+cr)
            pair, remainder = divmod(numerator, 2)
            if remainder or not 0 <= pair <= 2*base-2:
                continue
            zl, zh = pair+cl-base*ncl, pair+ncr-base*cr
            if not (0 <= zl < base and 0 <= zh < base):
                continue
            new_highs = (high,) + highs
            new_carries = (ncl, ncr, ndl, ndr) + carries
            if j:
                low = pair-old_highs[j-1]
                if 0 <= low < base:
                    visit(j-1, low, new_highs, new_carries)
                continue
            for x in range(max(0, pair-base+1), min(base-1, pair)+1):
                y = pair-x
                if radius == 1 and new_highs[-1] != y:
                    continue
                new_lows = (lows+(x,))[-radius:]
                new_hq = (old_hq+(y,))[-(radius-1):] if radius > 1 else ()
                target = (min(radius, depth+1), new_highs[:-1], new_lows, new_hq, new_carries)
                result.add((target, x, y))

    visit(m-1, required_low, (), ())
    return result


def center(base, radius, state, even=False):
    depth, highs, lows, hq, carries = state
    if depth < radius:
        return False
    offset = 4 if even else 0
    cl, cr, dl, dr = carries[offset:offset+4]
    if cl != cr or dl != dr:
        return False
    middle = []
    for j in range(2 if even else 1, 2*radius):
        cl, cr, dl, dr = carries[4*j:4*j+4]
        extended = middle+[highs[j-1]]
        carry, z = cl, []
        for left, right in zip(extended, reversed(extended)):
            carry, digit = divmod(left+right+carry, base)
            z.append(digit)
        if carry != cr:
            return False
        carry, middle = dl, []
        for left, right in zip(z, reversed(z)):
            carry, digit = divmod(left+right+carry, base)
            middle.append(digit)
        if carry != dr:
            return False
    wanted = (() if even and radius == 1 else
              lows+tuple(reversed(hq[:-1] if even else hq)))
    return tuple(middle) == wanted


def even_center(base, radius, state, target, low, high):
    if state[0] < radius or low != high:
        return False
    cl, cr, dl, dr = state[4][:4]
    return (target[4][:4] == (cr, cl, dr, dl)
            and center(base, radius, target, even=True))


def scalar_return(base, radius, digits):
    def value(ds):
        result = 0
        for d in ds:
            result = result*base+d
        return result

    def word(n, width):
        out = []
        for _ in range(width):
            n, d = divmod(n, base)
            out.append(d)
        assert n == 0
        return out[::-1]

    start = list(digits)
    for _ in range(2*radius):
        width = len(digits)
        z = value(digits)+base*value(digits[::-1])+base-1-base**width
        if not 0 <= z < base**(width+1):
            return False
        zd = word(z, width+1)
        image = z+1+value(zd[::-1])
        if not 0 <= image < base**(width+1):
            return False
        digits = word(image, width+1)
    return digits == [base-1]*radius+start+[0]*radius


def validate_row(row, radius):
    base = row['base']
    states = {s['id']: freeze(s['state']) for s in row['states']}
    assert initial(base, radius) == {states[s] for s in row['initial_states']}
    reconstructed = {}
    for s in row['states']:
        state = states[s['id']]
        assert s['odd_center'] == center(base, radius, state)
        if not s['expanded']:
            continue
        edges = inverse_edges(base, radius, state)
        recorded = {(states[e['target']], e['low'], e['high']) for e in s['edges']}
        assert edges == recorded, (base, state, edges-recorded, recorded-edges)
        assert len(recorded) == len(s['edges'])
        reconstructed[s['id']] = s['edges']
        for e in s['edges']:
            assert e['even_center'] == even_center(base, radius, state, states[e['target']], e['low'], e['high'])
    assert row['complete_graph'] and len(reconstructed) == len(states)
    reached, queue = set(row['initial_states']), deque(row['initial_states'])
    while queue:
        for e in reconstructed[queue.popleft()]:
            if e['target'] not in reached:
                reached.add(e['target'])
                queue.append(e['target'])
    assert reached == set(states)
    for w in row['witnesses']:
        assert scalar_return(base, radius, w['digits_most_first'])
    indexed = {s['id']: s for s in row['states']}
    counts = Counter(row['initial_states'])
    comparisons, scalar_checks = 0, 0
    for depth in range(2):
        for even in (False, True):
            width = 2*depth+1+int(even)
            if width < 2*radius-1:
                continue
            expected = sum(scalar_return(base, radius, list(ds))
                           for ds in itertools.product(range(base), repeat=width))
            actual = (sum(n*sum(e['even_center'] for e in indexed[s]['edges']) for s,n in counts.items())
                      if even else sum(n for s,n in counts.items() if indexed[s]['odd_center']))
            assert actual == expected, (base, width, actual, expected)
            scalar_checks += base**width
            comparisons += 1
        nxt = Counter()
        for s,n in counts.items():
            for e in indexed[s]['edges']:
                nxt[e['target']] += n
        counts = nxt
    return {'base': base, 'inverse_transition_sets_checked': len(reconstructed),
            'independent_center_checks': len(states), 'scalar_cores_checked': scalar_checks,
            'accepted_count_comparisons': comparisons,
            'integer_witness_checks': len(row['witnesses'])}


def compare_to_four_step(long_row, short_row):
    """Decide language containment by a graph/subset product, at all widths."""
    states = {s['id']: s for s in long_row['states']}
    short = {tuple(s['state']): s for s in short_row['states']}
    initial_short = list(map(tuple, short_row['initial_states']))
    starts = []
    for s in long_row['initial_states']:
        low = states[s]['state'][2][0]
        starts.append((s, frozenset(t for t in initial_short if t[0] == low)))
    seen, queue = set(starts), deque(starts)
    while queue:
        s, subset = queue.popleft()
        if states[s]['odd_center']:
            assert any(short[t]['odd_center_accepting'] for t in subset)
        for e in states[s]['edges']:
            matches = [edge for t in subset for edge in short[t]['edges']
                       if (edge['low_w_digit'],edge['high_w_digit']) == (e['low'],e['high'])]
            if e['even_center']:
                assert any(edge['even_center_accepting'] for edge in matches)
            target = (e['target'], frozenset(tuple(edge['target']) for edge in matches))
            if target not in seen:
                seen.add(target)
                queue.append(target)
    short_checks = 0
    for width in (0,1,2):
        for ds in itertools.product(range(long_row['base']), repeat=width):
            short_checks += 1
            if scalar_return(long_row['base'],2,list(ds)):
                assert scalar_return(long_row['base'],1,list(ds))
    return {'base': long_row['base'], 'product_states_exhausted': len(seen),
            'short_cores_checked': short_checks,
            'conclusion': 'every_eight_step_core_return_already_has_a_four_step_return'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=Path('results/long_core_return_automata_radius2.json'))
    parser.add_argument('--output', type=Path, default=Path('results/long_core_return_validation.json'))
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    rows = []
    for row in data['rows']:
        result = validate_row(row, data['radius'])
        rows.append(result)
        print(json.dumps(result), flush=True)
    shorter = json.loads(Path('results/core_return_automata_bases2_36.json').read_text())
    short_by_base = {r['base']:r for r in shorter['rows']}
    comparisons = [compare_to_four_step(row, short_by_base[row['base']])
                   for row in data['rows'] if row['base'] in (2,26)]
    result = {'status': 'independent_long_core_graph_validation_passed',
              'source': str(args.input), 'radius': data['radius'], 'rows': rows,
              'all_width_language_containment': comparisons,
              'scope': 'fixed radius and the listed bases only; all core widths'}
    args.output.write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps({'all_width_language_containment':comparisons}))


if __name__ == '__main__':
    main()
