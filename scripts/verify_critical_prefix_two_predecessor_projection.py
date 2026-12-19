#!/usr/bin/env python3
"""Exact two-row projection controls and uniform constructive inequalities.

The raw two-row NFA below does not use the height theorem, aligned carry
filter, or one-preimage bit language. Only the stationary reference word
and generic language-DAG operations are inherited.
"""
from collections import defaultdict
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import root_cycle
from lychrelf.critical_odd_growth import LanguageDAG

NOTE = 'docs/critical-prefix-two-predecessor-projection.md'
SCRIPT = 'scripts/verify_critical_prefix_two_predecessor_projection.py'
REPORT = 'results/critical_prefix_two_predecessor_projection.json'
ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
BASES = (51, 65, 75, 113, 141, 147, 173, 185, 515, 767)


def raw_inverse(base, state, output):
    """Solve all sixteen carry cases directly from the four columns."""
    a, d, e, f, pending = state
    answer = set()
    for A, D, E, F in product((0, 1), repeat=4):
        twice = output-pending-a-D-e+base*(A+d+E)
        if twice % 2:
            continue
        x = twice//2
        u, v = x+a-base*A, x+D-base*d
        low, high = u+v+e-base*E, u+v+F-base*f
        if 0 <= x <= 2*base-2 and all(0 <= z < base for z in (u, v, low, high)):
            assert low+pending == output
            answer.add((x, (A, D, E, F, high)))
    return tuple(sorted(answer))


def parameters(base):
    walk = root_cycle(base)
    j = next(i for i, row in enumerate(walk) if row['second_sum'] == base-1)
    ell = 0
    while j-ell-1 >= 0 and walk[j-ell-1]['class'] in ('B', 'C'):
        ell += 1
    assert j-ell-1 >= 0
    kind = walk[j]['class']
    assert kind in ('A', 'D')
    return walk, j, ell, -1 if kind == 'A' else 1


def recipe(base, walk, j, ell, sigma):
    target = tuple(row['input_symbol'] for row in walk[:j+2])
    words = [target]
    for last in (False, True):
        word = list(target)
        for i in (j-1, j) + ((j+1,) if last else ()):
            word[i] += sigma*(base//2)
        words.append(tuple(word))
    for early in range(j-ell-1, j-1):
        for ending in ((), (j,), (j, j+1)):
            word = list(target)
            word[early] += (2*walk[early]['state'][1]-1)*(base//2)
            for i in ending:
                word[i] += sigma*(base//2)
            words.append(tuple(word))
    assert len(set(words)) == len(words) == 3*(ell+1)
    return target, tuple(sorted(words))


def complete_projection(base, target):
    """All pairs of raw carry paths W -> C -> target; retain C labels."""
    layers = [list(product(ROOTS, repeat=2))]
    edge_layers = []
    for required in target:
        targets, edges = set(), set()
        for source, (first, second) in enumerate(layers[-1]):
            for intermediate, first_after in raw_inverse(base, first, required):
                for _, second_after in raw_inverse(base, second, intermediate):
                    following = first_after, second_after
                    targets.add(following)
                    edges.add((source, intermediate, following))
        following = sorted(targets)
        indices = {state: i for i, state in enumerate(following)}
        edge_layers.append(sorted((source, symbol, indices[state])
                                  for source, symbol, state in edges))
        layers.append(following)
    dag = LanguageDAG(base)
    after = [1]*len(layers[-1])
    for phase in range(len(target)-1, -1, -1):
        outgoing = [defaultdict(int) for _ in layers[phase]]
        for source, symbol, following in edge_layers[phase]:
            outgoing[source][symbol] = dag.union(outgoing[source][symbol], after[following])
        after = [dag.node(edges.items()) for edges in outgoing]
    projected = 0
    for root in after:
        projected = dag.union(projected, root)
    return dag, projected, sum(map(len, layers)), sum(map(len, edge_layers))


def prescribed_path(base, inputs, outputs):
    paths = {q: ([], [q]) for q in ROOTS}
    for given, required in zip(inputs, outputs):
        following = {}
        for q, (symbols, states) in sorted(paths.items()):
            for x, z in raw_inverse(base, q, required):
                if x == given:
                    following.setdefault(z, (symbols+[x], states+[z]))
        paths = following
    assert paths
    return next(iter(paths.values()))


def constructive_path(base, walk, j, sigma, word):
    m, f = base//2, int(sigma == -1)
    refs = [walk[0]['state']] + [row['target_state'] for row in walk[:j+2]]
    reference_rho = [q[4]+q[1]-q[0] for q in refs]
    heights = [0]
    for C, row in zip(word, walk):
        assert (C-row['input_symbol']) % m == 0
        epsilon = (C-row['input_symbol'])//m
        heights.append(epsilon-heights[-1])
    lifted = [r+m*h for r, h in zip(reference_rho, heights)]
    assert all(0 <= r <= 2*m for r in lifted)
    assert (2*m if f else 0) not in lifted
    q = (0, 0, 1, f, f)
    inputs, states = [], [q]
    for output, R in zip(word, lifted[1:]):
        a, d, e, _, pending = q
        D = (R-a) % 2
        x = (R-a-D)//2+base*d+m*f
        q = (d, D, f, f, R)
        assert (x, q) in raw_inverse(base, states[-1], output)
        inputs.append(x)
        states.append(q)
    return inputs, states, heights, lifted


def reversal(value, width, base):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = result*base+digit
    assert value == 0
    return result


def literal_closure(base, inputs, outputs, states):
    """Close this one path with its own constant-response finite tail."""
    d, f = states[-1][1], states[-1][3]
    tails = {(0, 0): (0,), (0, 1): (0, base//2+1),
             (1, 0): (1, base-1), (1, 1): (base-1,)}
    tail = tails[d, f]
    low = [min(x, base-1) for x in inputs]
    high = [x-y for x, y in zip(inputs, low)]
    word = low+list(tail)+high[::-1]
    width = len(word)
    value = sum(x*base**i for i, x in enumerate(word))
    first = value+reversal(value, width, base)
    assert first < base**width
    result = first+reversal(first, width, base)+1
    output_word = []
    for _ in range(width+1):
        result, digit = divmod(result, base)
        output_word.append(digit)
    assert result == 0
    assert tuple(output_word[i]+output_word[-1-i] for i in range(len(inputs))) == tuple(outputs)
    return dict(tail=tail, source_digits_low_first=word, output_digits_low_first=output_word)


def constructive_inequalities():
    """Unbounded certificate for all m>=4 and permitted normalized R.

    Write R=2q+r. Every inequality is affine in m and q; evaluate its
    minimum on the exact q interval, then certify that affine function
    on the whole half-line m>=4. No finite upper bound is used.
    """
    records = []
    for f, r, a, d in product((0, 1), repeat=4):
        D = (r-a) % 2
        lower_q = int(f == 0 and r == 0)
        upper_q = (1, 0 if f == 0 and r == 0 else -1)
        digits = {'u': (f, 1, (r+a-D)//2),
                  'v': (f, 1, (r-a+D)//2),
                  'x': (f+2*d, 1, (r-a-D)//2+d)}
        checks = []
        for name, expression in digits.items():
            upper = (4 if name == 'x' else 2, 0, 0)
            for label, expr in ((name, expression),
                                ('upper-'+name, tuple(x-y for x, y in zip(upper, expression)))):
                am, aq, constant = expr
                if aq >= 0:
                    slope, intercept = am, aq*lower_q+constant
                else:
                    slope, intercept = am+aq*upper_q[0], constant+aq*upper_q[1]
                assert slope >= 0 and 4*slope+intercept >= 0
                checks.append(dict(label=label, expression=expr,
                                   minimum=(slope, intercept)))
        records.append(dict(f=f, parity=r, a=a, d=d, D=D,
                            q_lower=lower_q, q_upper=upper_q, inequalities=checks))
    assert len(records) == 16
    # f=0 root R+1 is 2m-2 or m-2, inside [0,2m].
    root_checks = [(2, -2), (1, -2), (0, 2), (1, 2)]
    assert all(a >= 0 and 4*a+c >= 0 for a, c in root_checks)
    return dict(domain='integer m>=4; 0<=R<2m if f=1; 0<R<=2m if f=0',
                cases=records, root_digit_inequalities=root_checks)


def audit_base(base):
    walk, j, ell, sigma = parameters(base)
    target, words = recipe(base, walk, j, ell, sigma)
    dag, projected, states, edges = complete_projection(base, target)
    expected = 0
    for word in words:
        expected = dag.union(expected, dag.singleton(word))
    assert projected == expected and dag.count(projected) == 3*(ell+1)
    controls = []
    for word in words:
        inputs, path, heights, lifted = constructive_path(base, walk, j, sigma, word)
        _, final_path = prescribed_path(base, word, target)
        controls.append(dict(intermediate=word, heights=heights, lifted=lifted,
                             predecessor=inputs, constructive_carry_states=path,
                             first_edge=literal_closure(base, inputs, word, path),
                             final_edge=literal_closure(base, word, target, final_path)))
    nodes, remap = dag.export([projected])
    return dict(base=base, first_critical_index=j, critical_class=walk[j]['class'],
                preceding_unequal_run=ell, target=target, count=len(words),
                raw_product_states=states, raw_product_edges=edges,
                projected_nodes=nodes, projected_root=remap[projected],
                constructive_and_literal_controls=controls)


def main():
    inequalities = constructive_inequalities()
    records = [audit_base(base) for base in BASES]
    sources = (NOTE, SCRIPT, 'docs/odd-stationary-preimages.md',
               'docs/odd-repeated-preimage-strips.md', 'docs/odd-live-preimage-strips.md',
               'docs/critical-prefix-entry-languages.md',
               'lychrelf/auxiliary_stationary_rays.py', 'lychrelf/critical_odd_growth.py')
    report = dict(status='passed', theorem_scope='stationary-positive odd b>5 with a critical site',
                  projected_object='C with raw prefix paths W -> C -> T, T through first critical+1',
                  uniform_constructive_inequalities=inequalities,
                  complete_bounded_projection_controls=records,
                  compatible_two_step_finite_orbit_asserted=False,
                  bounded_entry_delay_asserted=False,
                  short_kernel_return_exclusion_asserted=False,
                  source_sha256={p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources})
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='passed', bases=len(records),
                          projected_words=sum(r['count'] for r in records),
                          literal_edge_closures=2*sum(r['count'] for r in records),
                          unbounded_inequality_cases=len(inequalities['cases'])), indent=2))


if __name__ == '__main__':
    main()
