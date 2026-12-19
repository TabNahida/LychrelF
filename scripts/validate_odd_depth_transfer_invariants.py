"""Independent raw-column products, symbolic lift identity, and affine checks."""
from collections import defaultdict
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base, root_cycle
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_repeated_preimage_strips import rebuild, raw_edges, word_count
from scripts.validate_odd_live_preimage_strips import filter_aligned
from scripts.validate_odd_stationary_preimages import raw_reference
from scripts.validate_odd_noncritical_growth import plus, times, const, minus, digit, feasible

CHECKPOINT = 'results/interface_checkpoint_verification.json'
CHECKPOINT_SHA = '1562310819206ba3f5e84a857aaf4f34bb99bd932b2ac24d7fc1b216abcd04bc'
ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
BOUND_FILES = {CHECKPOINT, 'docs/odd-depth-transfer-invariants.md',
    'lychrelf/odd_depth_transfer_invariants.py', 'scripts/certify_odd_depth_transfer_invariants.py',
    'scripts/validate_odd_depth_transfer_invariants.py', 'tests/test_odd_depth_transfer_invariants.py',
    'lychrelf/auxiliary_stationary_rays.py', 'lychrelf/odd_repeated_preimage_strips.py',
    'lychrelf/odd_live_preimage_strips.py', 'lychrelf/critical_odd_growth.py',
    'lychrelf/odd_auxiliary_growth.py', 'scripts/validate_odd_repeated_preimage_strips.py',
    'scripts/validate_odd_live_preimage_strips.py', 'scripts/validate_odd_stationary_preimages.py',
    'scripts/validate_odd_noncritical_growth.py', 'scripts/validate_critical_odd_growth.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py'}


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def normalized(state):
    return state[4]+state[2]-state[3]


def symbolic_lift_identity():
    """Expand in formal m,s,v,z; q=2v+u handles every integer quotient."""
    zero = (0, 0, 0, 0)
    def constant(x):
        return {zero: x} if x else {}
    def add(*terms):
        result = defaultdict(int)
        for term in terms:
            for key, coefficient in term.items():
                result[key] += coefficient
        return {key: coefficient for key, coefficient in result.items() if coefficient}
    def multiply(a, b):
        result = defaultdict(int)
        for x, xx in a.items():
            for y, yy in b.items():
                result[tuple(i+j for i, j in zip(x, y))] += xx*yy
        return {key: coefficient for key, coefficient in result.items() if coefficient}
    def scale(n, a):
        return {key: n*value for key, value in a.items() if n*value}
    m, s, v, z = [{tuple(int(i == j) for i in range(4)): 1} for j in range(4)]
    modulus = add(scale(2, m), constant(2))
    for u in (0, 1):
        q = add(scale(2, v), constant(u))
        left = add(multiply(multiply(s, modulus), q),
                   scale(2, multiply(multiply(s, modulus), z)),
                   scale(-u, multiply(s, modulus)))
        right = scale(2, multiply(multiply(s, modulus), add(v, z)))
        assert left == right
    cases = 0
    for c, d, dd, a, high, f, A, D, E in product((0, 1), repeat=9):
        x = A+high+f-d-1
        y = c+dd+1-d-a-D-E
        assert -2 <= x <= 2 and -3 <= y <= 3 and -5 <= x+y <= 5
        old_g, new_g = (a-c)-(high-d), (A-d)-(D-dd)
        assert x+y == new_g-old_g+f-E
        if E == f:
            assert abs(x+y) <= 4
        if (a, high, A, D, E) == (c, d, d, dd, f):
            assert x+y == 0 and abs(x) <= 1
        for u in (0, 1):
            q = add(scale(2, v), constant(u))
            raw = add(multiply(multiply(s, modulus), q),
                      multiply(s, add(scale(2*x, m), constant(x+y))),
                      scale(2, multiply(multiply(s, modulus), z)))
            coordinates = add(scale(2*(x+u), multiply(m, s)),
                              scale(x+y+2*u, s))
            remainder = scale(2, multiply(multiply(s, modulus), add(v, z)))
            assert add(raw, scale(-1, coordinates)) == remainder
        cases += 1
    return {'unbounded_quotient_parity_identities': 2, 'carry_coefficient_cases': cases,
            'full_symbolic_lift_identities': 2*cases}


def verify_even_half_rigidity():
    count = 0
    for c, d, dd in product((0, 1), repeat=3):
        m, b, _, r, rr, common = raw_reference((0, c, d, dd))
        common = common+[plus(m, const(-4))]
        for h, hh in product((-1, 0, 1), repeat=2):
            if h+hh not in (d-1, d):
                continue
            for e, f, F, A, D in product((0, 1), repeat=5):
                if (A, D) == (d, dd):
                    continue
                pending = plus(r, times(h, m), const(-e+f))
                next_pending = plus(rr, times(hh, m), const(-f+F))
                low = plus(rr, times(hh, m), const(e-f))
                rhs = plus(rr, times(hh, m), const(-c-D-f), times(A+d+f, b))
                if any(value % 2 for value in rhs):
                    continue
                x = tuple(value//2 for value in rhs)
                u, v = plus(x, const(c), times(-A, b)), plus(x, const(D), times(-d, b))
                constraints = common+[x, minus(plus(times(2, b), const(-2)), x)]
                for value in (pending, next_pending, low, u, v):
                    constraints += digit(value, b)
                assert feasible(constraints) is None
                count += 1
    assert count == 320
    return count


def bound_table(base, maximum_depth, length):
    bounds = {2: [(1, 0)]*(length+1)}
    beta, gamma = (7, 7) if base == 5 else (3, 0) if base % 4 == 1 else (5, 4)
    if maximum_depth >= 3:
        bounds[3] = [(beta*i, gamma*i) for i in range(length+1)]
    for depth in range(4, maximum_depth+1):
        h = k = 0
        row = [(0, 0)]
        for phase in range(1, length+1):
            a, z = bounds[depth-1][phase]
            h += a+3*2**(depth-2)
            k += z+7*2**(depth-3)
            row.append((h, k))
        bounds[depth] = row
    return bounds


def live(graph):
    answer = [None]*len(graph['layers'])
    answer[-1] = set(graph['accepting'])
    for i in range(len(graph['edges'])-1, -1, -1):
        answer[i] = {edge[0] for edge in graph['edges'][i] if edge[-1] in answer[i+1]}
    return answer


def lower_fields(state, depth):
    if depth == 2:
        h, _, carry, _ = state
        return carry, h, 0
    _, carry, h, k, _ = state
    return carry, h, k


def compose(base, depth, old, avoid, bounds):
    walk = root_cycle(base)
    retained = live(old)
    layers = [sorted((index, carry, 0, 0, False) for index in retained[0] for carry in ROOTS)]
    edges, odd = [], 0
    for i, old_edges in enumerate(old['edges']):
        outputs = defaultdict(set)
        for source, output, _, target in old_edges:
            if target in retained[i+1]:
                outputs[source].add((output, target))
        reference = walk[i]
        c, d = reference['state'][:2]
        target_ref = reference['target_state']
        dd, r = target_ref[1], target_ref[4]+target_ref[1]-target_ref[0]
        targets, records = set(), set()
        for index, (old_index, carry, h, k, changed) in enumerate(layers[-1]):
            lower_old, _, _ = lower_fields(old['layers'][i][old_index], depth-1)
            a, high, _, f, _ = lower_old
            for output, old_target in outputs[old_index]:
                lower_new, previous_h, previous_k = lower_fields(old['layers'][i+1][old_target], depth-1)
                A, D, E = lower_new[:3]
                x, y = A+high+f-d-1, c+dd+1-d-a-D-E
                scale = 2**(depth-3)
                delta = scale*(normalized(lower_new)-r)-(base//2)*previous_h-previous_k
                quotient, remainder = divmod(delta, scale*(base+1))
                assert remainder == 0
                parity = quotient % 2
                following_h = previous_h+2*scale*x+2*scale*parity-h
                following_k = previous_k+scale*(x+y)+2*scale*parity-k
                assert 2*(output-reference['input_symbol']) == normalized(lower_new)-r+base*x+y
                for symbol, following in raw_edges(base, carry, output):
                    big_scale = 2*scale
                    assert (big_scale*(normalized(following)-r)-(base//2)*following_h-following_k) % (big_scale*(base+1)) == 0
                    assert abs(following_h) <= bounds[depth][i+1][0]
                    assert abs(following_k) <= bounds[depth][i+1][1]
                    key = (old_target, following, following_h, following_k,
                           bool(avoid and (changed or output != old['pattern'][i])))
                    targets.add(key)
                    records.add((index, symbol, output, key))
                    odd += parity
        next_layer = sorted(targets)
        indices = {state: j for j, state in enumerate(next_layer)}
        edges.append(sorted((a, x, y, indices[z]) for a, x, y, z in records))
        layers.append(next_layer)
        count_bound = (192 if base == 5 else 40 if base % 4 == 1 else 160)*(2 if avoid else 1)
        for stage in range(3, depth+1):
            h_bound, k_bound = bounds[stage][i+1]
            count_bound *= 16*(2*h_bound+1)*(2*k_bound+1)*(2 if avoid else 1)
        assert len(next_layer) <= count_bound
    accepted = set(old['accepting'])
    graph = {'layers': layers, 'edges': edges,
             'accepting': [i for i, (index, _, _, _, changed) in enumerate(layers[-1])
                           if index in accepted and (changed or not avoid)],
             'pattern': old['pattern']}
    return graph, odd


def verify_base(row):
    base = row['base']
    walk = root_cycle(base)
    assert row['pair_count'] == len(walk)
    controls = iter(row['controls'])
    kept = None
    for avoid in (False, True):
        maximum = 7 if avoid and base == 51 else 4 if avoid and base in (5, 767) else 3
        bounds = bound_table(base, maximum, len(walk))
        graph = rebuild(base, avoid)
        if base > 5:
            graph = filter_aligned(graph)
        graph['pattern'] = [reference['input_symbol'] for reference in walk]
        if base > 5 and base % 4 == 1:
            for phase, layer in enumerate(graph['layers']):
                reference = walk[phase % len(walk)]['state']
                assert len(layer) <= 40*(2 if avoid else 1)
                assert all(state[2][:2] == reference[:2] for state in layer)
        graphs = {2: graph}
        for depth in range(3, maximum+1):
            graph, odd = compose(base, depth, graph, avoid, bounds)
            graphs[depth] = graph
            control = next(controls)
            expected = {'avoid': avoid, 'depth': depth, 'states': sum(map(len, graph['layers'])),
                'edges': sum(map(len, graph['edges'])), 'maximum_layer_states': max(map(len, graph['layers'])),
                'maximum_absolute_H': max([abs(state[2]) for layer in graph['layers'] for state in layer] or [0]),
                'maximum_absolute_K': max([abs(state[3]) for layer in graph['layers'] for state in layer] or [0]),
                'odd_lift_edge_occurrences': odd, 'accepted_words': word_count(base, graph),
                'graph_sha256': sha256(encode(graph)).hexdigest()}
            assert control == expected
        if avoid and base in (5, 51):
            kept = graphs
    assert next(controls, None) is None
    raw_edges.cache_clear()
    return kept


def verify_naive_witness(saved, graphs):
    base, depth, phase = saved['base'], saved['depth'], saved['phase']
    graph, lower = graphs[depth], graphs[depth-1]
    def convert(state):
        return (state[0], tuple(state[1]), *state[2:])
    source, target = convert(saved['source']), convert(saved['target'])
    a, z = graph['layers'][phase].index(source), graph['layers'][phase+1].index(target)
    assert (a, saved['input'], saved['output'], z) in graph['edges'][phase]
    assert z in live(graph)[phase+1]
    old, new = lower['layers'][phase][source[0]], lower['layers'][phase+1][target[0]]
    assert json.loads(json.dumps(old)) == saved['lower_source']
    assert json.loads(json.dumps(new)) == saved['lower_target']
    previous_carry, previous_h, previous_k = lower_fields(new, depth-1)
    reference = root_cycle(base)[phase]['target_state']
    r = reference[4]+reference[1]-reference[0]
    scale, modulus = 2**(depth-3), base+1
    numerator = scale*(normalized(previous_carry)-r)-(base//2)*previous_h-previous_k
    assert numerator % (scale*modulus) == 0
    assert numerator//(scale*modulus) % 2 == saved['quotient_parity'] == 1
    assert saved['correct_heights'] == list(target[2:4])
    naive = [target[2]-2*scale, target[3]-2*scale]
    assert saved['naive_heights'] == naive
    error = (2*scale*(normalized(target[1])-r)-(base//2)*naive[0]-naive[1]) % (2*scale*modulus)
    assert saved['naive_residue_error'] == error != 0
    assert saved['edge_on_complete_accepted_prefix_path'] is True
    assert saved['finite_center_realizability_asserted'] is False


def verify_scope(data):
    assert data['schema'] == 'odd-depth-transfer-invariants-v1'
    assert data['maximum_control_base'] == 1001
    assert data['all_fixed_inverse_depths_theorem'] is True
    assert data['base_unbounded_coordinate_bounds'] is True
    assert data['first_carry_rigidity_class'] == 'b=1 mod 4, b>5'
    for key in ('uniform_bound_on_inverse_depth_asserted', 'finite_center_realizability_asserted',
                'ordinary_lychrel_existence_asserted'):
        assert data[key] is False


def verify(data, bindings=True):
    if bindings:
        assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1389
        assert set(data['source_hashes']) == BOUND_FILES
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    verify_scope(data)
    assert data['unbounded_even_half_bad_carry_systems'] == verify_even_half_rigidity() == 320
    symbolic = symbolic_lift_identity()
    expected = [base for base in range(5, 1002, 2) if positive_odd_base(base)]
    assert [row['base'] for row in data['bases']] == expected
    kept = {}
    for row in data['bases']:
        graphs = verify_base(row)
        if graphs is not None:
            kept[row['base']] = graphs
    assert [row['base'] for row in data['naive_lift_witnesses']] == [5, 51]
    for witness in data['naive_lift_witnesses']:
        verify_naive_witness(witness, kept[witness['base']])
    return {'passed': True, 'control_bases': len(expected),
            'complete_annotated_graphs': sum(len(row['controls']) for row in data['bases']),
            'unbounded_even_half_bad_carry_systems': 320, **symbolic,
            'naive_lift_counterexamples_verified': 2,
            'fixed_depth_theorem_is_not_uniform_termination': True}


def main():
    sys.setrecursionlimit(10000)
    path = ROOT/'results/odd_depth_transfer_invariants_certificate.json.gz'
    data = json.loads(gzip.decompress(path.read_bytes()))
    report = verify(data)
    report.update(certificate_sha256=sha256(path.read_bytes()).hexdigest(), checkpoint=CHECKPOINT,
                  checkpoint_sha256=CHECKPOINT_SHA, preserved_non_overview_bindings=1389,
                  source_hashes=data['source_hashes'])
    (ROOT/'results/odd_depth_transfer_invariants_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: value for key, value in report.items() if key != 'source_hashes'}))


if __name__ == '__main__':
    main()
