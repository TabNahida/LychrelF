"""Independently rebuild residue-strip controls from the raw addition columns."""
from collections import defaultdict
from functools import lru_cache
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
from scripts.validate_critical_odd_growth import AuditLanguages
from scripts.validate_odd_stationary_preimages import raw_reference
from scripts.validate_odd_noncritical_growth import plus, times, const, minus, digit, feasible

CHECKPOINT = 'results/structure_checkpoint_verification.json'
CHECKPOINT_SHA = 'd00bbeb7ad1c6141a5f30bfbfe732e7a8e75446b03598ed45eff84874b951203'
ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
BOUND_FILES = {CHECKPOINT, 'docs/odd-repeated-preimage-strips.md',
    'lychrelf/odd_repeated_preimage_strips.py',
    'scripts/certify_odd_repeated_preimage_strips.py',
    'scripts/validate_odd_repeated_preimage_strips.py',
    'tests/test_odd_repeated_preimage_strips.py',
    'docs/odd-stationary-preimages.md', 'lychrelf/auxiliary_stationary_rays.py',
    'lychrelf/critical_odd_growth.py', 'lychrelf/odd_auxiliary_growth.py',
    'scripts/validate_odd_stationary_preimages.py',
    'scripts/validate_odd_noncritical_growth.py',
    'scripts/validate_critical_odd_growth.py',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py'}


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


@lru_cache(None)
def raw_edges(base, state, output):
    """Recover first digits from their sum and difference; do not use rho."""
    a, d, e, f, pending = state
    low = output-pending
    if not 0 <= low < base:
        return ()
    found = set()
    for A, D, E in product((0, 1), repeat=3):
        total = low-e+base*E
        difference = a-D-base*(A-d)
        if (total+difference) % 2:
            continue
        u, v = (total+difference)//2, (total-difference)//2
        x = u-a+base*A
        if not (0 <= u < base and 0 <= v < base and 0 <= x <= 2*base-2):
            continue
        assert v == x+D-base*d
        for F in (0, 1):
            P = u+v+F-base*f
            if 0 <= P < base:
                found.add((x, (A, D, E, F, P)))
    return tuple(sorted(found))


def forward_columns(base, state):
    """Independent exhaustive local oracle, enumerating input sums forwards."""
    a, d, e, f, pending = state
    by_output = defaultdict(set)
    for x in range(2*base-1):
        A, u = divmod(x+a, base)
        for D in (0, 1):
            v = x+D-base*d
            if not 0 <= v < base:
                continue
            E, low = divmod(u+v+e, base)
            for F in (0, 1):
                P = u+v+F-base*f
                if 0 <= P < base:
                    by_output[low+pending].add((x, (A, D, E, F, P)))
    return {y: tuple(sorted(edges)) for y, edges in by_output.items()}


def verify_local(rows):
    assert [row['base'] for row in rows] == list(range(3, 22, 2))
    total = 0
    for row in rows:
        base = row['base']
        digest, edges, cases = sha256(), 0, 0
        for flags in product((0, 1), repeat=4):
            for pending in range(base):
                state = flags+(pending,)
                outputs = forward_columns(base, state)
                for output in range(2*base-1):
                    found = outputs.get(output, ())
                    assert raw_edges(base, state, output) == found
                    digest.update(encode((state, output, found))+b'\n')
                    edges += len(found)
                    cases += 1
        assert row == {'base': base, 'state_output_cases': cases,
                       'local_edges': edges, 'sha256': digest.hexdigest()}
        total += cases
        raw_edges.cache_clear()
    return total


def verify_escape_systems():
    count = 0
    for parity, c, d, dd, e, f in product((0, 1), repeat=6):
        m, b, s, r, _, constraints = raw_reference((parity, c, d, dd))
        if d == 0:
            pending = plus(r, m, const(-e+f))
            low = minus(minus(s, m), pending)
            if c == 0:
                constraints.append(plus((0, 1, 0), const(-1)))
        else:
            pending = plus(r, times(-1, m), const(-e+f))
            low = minus(plus(s, m), pending)
            if c == 1:
                constraints.append(plus(times(2, m), (0, -1, 0), const(-1)))
        assert feasible(constraints+digit(pending, b)+digit(low, b)) is None
        count += 1
    assert count == 64
    return count


def rebuild(base, avoid):
    walk = root_cycle(base)
    critical = {i: row['state'][0] for i, row in enumerate(walk)
                if row['second_sum'] == base-1}
    layers, edges = [[(0, (), state, False) for state in ROOTS]], []
    for i, reference in enumerate(walk):
        pending, targets = [], set()
        for source, (height, history, carry, changed) in enumerate(layers[-1]):
            for bit in (0, 1):
                if i-1 in critical:
                    triple = history+(bit,)
                    if critical[i-1] == 0 and triple[1] and triple != (1, 1, 1):
                        continue
                    if critical[i-1] == 1 and not triple[1] and triple != (0, 0, 0):
                        continue
                offset = bit+reference['state'][1]-1
                output = reference['input_symbol']+(base//2)*offset
                for x, target_carry in raw_edges(base, carry, output):
                    key = (offset-height, (history+(bit,))[-2:], target_carry,
                           bool(avoid and (changed or offset)))
                    targets.add(key)
                    pending.append((source, x, bit, key))
        layer = sorted(targets)
        index = {state: j for j, state in enumerate(layer)}
        edges.append(sorted((source, x, bit, index[target])
                            for source, x, bit, target in pending))
        layers.append(layer)
        assert len(layer) <= (384 if avoid else 192)
        next_ref = reference['target_state']
        r = next_ref[4]+next_ref[1]-next_ref[0]
        for height, _, state, _ in layer:
            assert height in (-1, 0, 1)
            assert (state[4]+state[2]-state[3]-r-(base//2)*height) % (base+1) == 0
    accepting = [i for i, state in enumerate(layers[-1]) if not avoid or state[-1]]
    return {'layers': layers, 'edges': edges, 'accepting': accepting}


def word_count(base, graph):
    languages = AuditLanguages(base)
    accepted = set(graph['accepting'])
    roots = [int(i in accepted) for i in range(len(graph['layers'][-1]))]
    for i in range(len(graph['edges'])-1, -1, -1):
        pending = [defaultdict(int) for _ in graph['layers'][i]]
        for source, x, _, target in graph['edges'][i]:
            pending[source][x] = languages.join(pending[source][x], roots[target])
        roots = [languages.intern(outgoing.items()) for outgoing in pending]
    root = 0
    for item in roots:
        root = languages.join(root, item)
    count = languages.cardinality(root)
    for name in ('join', 'subtract', 'cardinality', 'predecessor'):
        getattr(AuditLanguages, name).cache_clear()
    return count


def accepted_switches(graph, kind):
    live, found = set(graph['accepting']), []
    for i in range(len(graph['edges'])-1, -1, -1):
        previous = set()
        for source, _, _, target in graph['edges'][i]:
            if target not in live:
                continue
            previous.add(source)
            old, new = graph['layers'][i][source][2], graph['layers'][i+1][target][2]
            if new[0] != old[1] if kind == 'first' else new[2] != old[3]:
                found.append(i)
        live = previous
    return found


def verify_witness(base, avoid, graph, kind, saved):
    switches = accepted_switches(graph, kind)
    assert (saved is None) == (not switches)
    if saved is None:
        return
    assert saved['kind'] == kind
    assert saved['switch_phase'] in switches
    walk = root_cycle(base)
    length = len(walk)
    assert all(len(saved[key]) == length for key in ('input_word', 'intermediate_word', 'bits'))
    assert len(saved['states']) == length+1
    states = [(h, tuple(history), tuple(carry), flag) for h, history, carry, flag in saved['states']]
    assert states[0] in graph['layers'][0]
    current = graph['layers'][0].index(states[0])
    for i, reference in enumerate(walk):
        bit = saved['bits'][i]
        y = reference['input_symbol']+(base//2)*(bit+reference['state'][1]-1)
        assert saved['intermediate_word'][i] == y
        assert (saved['input_word'][i], states[i+1][2]) in raw_edges(base, states[i][2], y)
        following = graph['layers'][i+1].index(states[i+1])
        assert (current, saved['input_word'][i], bit, following) in graph['edges'][i]
        current = following
    assert current in graph['accepting']
    i = saved['switch_phase']
    old, new = states[i][2], states[i+1][2]
    assert new[0] != old[1] if kind == 'first' else new[2] != old[3]
    defects = [i for i, state in enumerate(states[1:])
               if (state[2][4]+state[2][2]-state[2][3]) % (base+1) in (0, base-1, base)]
    assert saved['defect_phases'] == defects


def verify_base(row):
    base = row['base']
    walk = root_cycle(base)
    assert row['pair_count'] == len(walk)
    critical = [[i, r['class']] for i, r in enumerate(walk) if r['second_sum'] == base-1]
    assert row['critical_sites'] == critical
    m, N = base//2, 2*base+7
    landmarks = []
    for i, reference in enumerate(walk):
        c, d, _, _, k = reference['state']
        if k+d-c in {0, 2*m, m-2, m-1, m, m+1, m+2}:
            code = 4*reference['coordinate'] % N
            assert code in {sign*x % N for sign in (-1, 1) for x in (3, 5, 6, 7, 9, 11)}
            landmarks.append([i, code])
    assert row['candidate_switch_landmarks'] == landmarks and len(landmarks) <= 12
    assert len(row['controls']) == 2
    for avoid, control in zip((False, True), row['controls']):
        graph = rebuild(base, avoid)
        assert control['avoid_stationary_intermediate'] is avoid
        assert control['states'] == sum(map(len, graph['layers']))
        assert control['edges'] == sum(map(len, graph['edges']))
        assert control['maximum_layer_states'] == max(map(len, graph['layers']))
        assert control['graph_sha256'] == sha256(encode(graph)).hexdigest()
        assert control['accepted_words'] == word_count(base, graph)
        assert set(control['switch_witnesses']) == {'first', 'second'}
        for kind, saved in control['switch_witnesses'].items():
            verify_witness(base, avoid, graph, kind, saved)
            for phase in accepted_switches(graph, kind):
                target = walk[(phase+1) % len(walk)]
                code = 4*target['coordinate'] % N
                allowed = (5, 7) if kind == 'second' else (3, 5, 6, 7, 9, 11)
                assert code in {sign*x % N for sign in (-1, 1) for x in allowed}
    raw_edges.cache_clear()


def verify(data, bindings=True):
    if bindings:
        assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1315
        assert set(data['source_hashes']) == BOUND_FILES
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    assert data['schema'] == 'odd-repeated-preimage-strips-v1'
    assert data['height_invariant'] == [-1, 0, 1]
    assert data['fixed_output_carry_state_bound'] == 16
    assert data['second_predecessor_phase_bound'] == 192
    assert data['intermediate_avoidance_phase_bound'] == 384
    assert data['switch_landmarks_per_root_block_bound'] == 12
    assert data['unbounded_height_escape_systems'] == verify_escape_systems() == 64
    assert data['all_positive_odd_bases_theorem'] is True
    for name in ('all_temporal_ranks_bounded_asserted', 'finite_center_realizability_asserted',
                 'all_critical_growth_cycles_excluded_asserted', 'ordinary_lychrel_existence_asserted'):
        assert data[name] is False
    local = verify_local(data['local_controls'])
    maximum = data['maximum_control_base']
    expected = [base for base in range(5, maximum+1, 2) if positive_odd_base(base)]
    assert [row['base'] for row in data['bases']] == expected
    for row in data['bases']:
        verify_base(row)
    return {'passed': True, 'control_bases': len(expected),
            'critical_control_bases': sum(bool(row['critical_sites']) for row in data['bases']),
            'complete_local_state_output_cases': local,
            'unbounded_escape_systems': 64,
            'complete_graphs': 2*len(expected),
            'maximum_observed_layer_states': max(control['maximum_layer_states']
                for row in data['bases'] for control in row['controls']),
            'all_base_conclusion_from_finite_sampling': False,
            'finite_center_realizability_asserted': False}


def main():
    sys.setrecursionlimit(10000)
    path = ROOT/'results/odd_repeated_preimage_strips_certificate.json.gz'
    data = json.loads(gzip.decompress(path.read_bytes()))
    report = verify(data)
    report.update(certificate_sha256=sha256(path.read_bytes()).hexdigest(),
                  source_hashes=data['source_hashes'], checkpoint=CHECKPOINT,
                  checkpoint_sha256=CHECKPOINT_SHA, preserved_non_overview_bindings=1315)
    (ROOT/'results/odd_repeated_preimage_strips_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: value for key, value in report.items() if key != 'source_hashes'}))


if __name__ == '__main__':
    main()
