"""Independent affine elimination, raw paths, and exact projected languages."""
from collections import defaultdict
from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base, root_cycle
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_stationary_preimages import raw_reference
from scripts.validate_odd_noncritical_growth import plus, times, const, minus, digit, feasible, value
from scripts.validate_odd_repeated_preimage_strips import rebuild, raw_edges
from scripts.validate_odd_live_preimage_strips import filter_aligned
from scripts.validate_critical_odd_growth import AuditLanguages
from scripts.validate_odd_depth_transfer_invariants import compose, bound_table

CHECKPOINT = 'results/boundary_checkpoint_verification.json'
CHECKPOINT_SHA = '3015e952fde13693880779869aa6381cdb5f0268879d6986c647f6eff1a4a2bf'
BOUND_FILES = {CHECKPOINT, 'docs/odd-rigid-depth-pulses.md',
 'lychrelf/odd_rigid_depth_pulses.py', 'lychrelf/odd_rigid_depth_symbolic.py',
 'scripts/certify_odd_rigid_depth_pulses.py', 'scripts/validate_odd_rigid_depth_pulses.py',
 'tests/test_odd_rigid_depth_pulses.py', 'lychrelf/auxiliary_stationary_rays.py',
 'lychrelf/odd_depth_transfer_invariants.py', 'lychrelf/odd_live_preimage_strips.py',
 'lychrelf/odd_repeated_preimage_strips.py', 'lychrelf/critical_odd_growth.py',
 'lychrelf/odd_noncritical_growth.py', 'scripts/validate_odd_stationary_preimages.py',
 'scripts/validate_odd_noncritical_growth.py', 'scripts/validate_odd_repeated_preimage_strips.py',
 'scripts/validate_odd_live_preimage_strips.py', 'scripts/validate_critical_odd_growth.py',
 'scripts/validate_odd_depth_transfer_invariants.py', 'scripts/validate_binary_guarded_returns.py',
 'scripts/validate_binary_flexible_returns.py', 'docs/odd-stationary-preimages.md',
 'docs/odd-depth-transfer-invariants.md', 'docs/odd-live-preimage-strips.md'}


def eq(a, b):
    error = minus(a, b)
    return [error, times(-1, error)]


def check_symbolic(data):
    modes, constructors, count = [], [], 0
    def record(saved, rows, key, extras, kind=None):
        nonlocal count
        assert saved['id'] == list(key)
        if kind is not None: assert saved['target_mode'] == kind
        witness = feasible(rows)
        assert (witness is None) == (saved['integer_witness'] is None)
        if saved['integer_witness'] is not None:
            assert all(value(row, *saved['integer_witness']) >= 0 for row in rows)
        for extra in extras: assert feasible(rows+extra) is None
        assert saved['excluded_systems'] == len(extras)
        count += len(extras)
    for mode in ('U', 'N', 'P'):
        for c, d, dd, bit in product((0, 1), repeat=4):
            if mode == 'N' and c == d or mode == 'P' and c != d: continue
            m, b, _, r, rr, rows = raw_reference((0, c, d, dd))
            rows += [plus(m, const(-4))]
            h = 0 if mode == 'U' else 2*c-1
            next_h = bit+d-1-h
            if next_h not in (-1, 0, 1): continue
            if mode == 'P': rows += eq(r, m)
            for rho in (plus(r, times(h, m)), plus(rr, times(next_h, m))): rows += digit(rho, b)
            extras = []
            if mode == 'U':
                kind = 'U' if next_h == 0 else 'N' if d != dd else 'P'
                if kind == 'P':
                    extras = [[plus(times(s, minus(rr, m)), const(-1))] for s in (-1, 1)]
            elif mode == 'N':
                kind = 'N' if d != dd else 'impossible'
                assert next_h == 2*d-1
                if kind == 'impossible': extras = [[]]
            else:
                kind = 'U' if next_h == 0 else 'T'
                assert next_h in (0, 1-2*c)
                if dd != c: extras.append([])
                extras += [[plus(times(s, minus(rr, times(2*c, m))), const(-1))] for s in (-1, 1)]
            record(data['mode_cases'][len(modes)], rows, (mode, c, d, dd, bit), extras, kind)
            modes.append(1)
    for c, d, dd, selected in product((0, 1), repeat=4):
        m, b, _, _, rr, rows = raw_reference((0, c, d, dd))
        rows += [plus(m, const(-4))]
        if selected:
            if d != dd: continue
            rows += eq(rr, m)
        rho = plus(rr, times((2*d-1) if selected else 0, m))
        # Construct the two first-sum digits before deriving the input sum.
        twice_u = plus(rho, const(c-dd), times(2, m))
        twice_v = plus(rho, const(-c+dd), times(2, m))
        assert not any(x % 2 for x in twice_u+twice_v)
        u, v = tuple(x//2 for x in twice_u), tuple(x//2 for x in twice_v)
        x = plus(u, const(-c), times(d, b))
        conditions = [x, minus(plus(times(2, b), const(-2)), x)]
        for expr in (u, v, rho): conditions += digit(expr, b)
        extras = [[plus(times(-1, item), const(-1))] for item in conditions]
        record(data['constructive_cases'][len(constructors)], rows, (c, d, dd, selected), extras)
        constructors.append(1)
    assert len(data['mode_cases']) == len(modes) == 28
    assert len(data['constructive_cases']) == len(constructors) == 12
    assert data['excluded_unbounded_systems'] == count == 126
    assert data['parameter_scope'] == 'all even m>=4, b=2m+1; stationary-positive hypothesis used globally'
    assert data['finite_base_sampling_used_as_proof'] is False
    for c, following in product((0, 1), repeat=2):
        left, middle = c, 1-c
        permitted = not (middle and not (left and following)) if c == 0 else not (not middle and (left or following))
        assert not permitted
    for sign, d, f in product((-1, 1), (0, 1), (0, 1)):
        assert (sign+2*(d+f-1)) % 2 == 1
        assert sign+2*(d+f-1) != 0
    return count


def check_bits(base, walk, bits):
    assert len(bits) == len(walk) and all(bit in (0, 1) for bit in bits)
    for i, row in enumerate(walk):
        if row['second_sum'] == base-1:
            left, middle, right = bits[i-1:i+2]
            if row['state'][0] == 0:
                assert not middle or left and right
            else:
                assert middle or not left and not right


def check_base(row):
    base = row['base'];walk = root_cycle(base);length = len(walk)
    assert row['pair_count'] == length
    sites = [(i, 2*r['state'][0]-1) for i, r in enumerate(walk) if r['second_sum'] == base-1]
    assert row['critical_sites'] == [list(item) for item in sites]
    expected = []
    for chosen in product((False, True), repeat=len(sites)):
        selected = [i for take, (i, _) in zip(chosen, sites) if take]
        pattern = row['pulse_patterns'][len(expected)]
        assert pattern['selected_critical_phases'] == selected
        heights = [0]*(length+1)
        for i, sign in sites:
            if i in selected: heights[i] = sign
        assert pattern['heights'] == heights
        bits = [heights[i]+heights[i+1]-walk[i]['state'][1]+1 for i in range(length)]
        check_bits(base, walk, bits)
        output = [w['input_symbol']+(base//2)*(bit+w['state'][1]-1) for w, bit in zip(walk, bits)]
        assert pattern['intermediate_word'] == output
        states = list(map(tuple, pattern['second_carries']))
        assert states[0] == (0, 0, 1, 1, 1) and len(states) == length+1
        assert len(pattern['predecessor_word']) == length
        for i, (x, y) in enumerate(zip(pattern['predecessor_word'], output)):
            assert (x, states[i+1]) in raw_edges(base, states[i], y)
            ref = walk[i]['target_state'];r = ref[4]+ref[1]-ref[0]
            assert states[i+1] == (*ref[:2], 1, 1, r+(base//2)*heights[i+1])
        expected.append(output)
    assert len(row['pulse_patterns']) == len(expected) == 2**len(sites)
    graph = filter_aligned(rebuild(base, False));dag = AuditLanguages(base)
    following = [1]*len(graph['layers'][-1]);live = set(range(len(following)))
    for phase in range(length-1, -1, -1):
        outgoing = [defaultdict(int) for _ in graph['layers'][phase]]
        preceding = set()
        for source, _, bit, target in graph['edges'][phase]:
            if target in live:
                h = graph['layers'][phase+1][target][0]
                assert h == 0 or h == dict(sites).get(phase+1)
                preceding.add(source)
            symbol = walk[phase]['input_symbol']+(base//2)*(bit+walk[phase]['state'][1]-1)
            outgoing[source][symbol] = dag.join(outgoing[source][symbol], following[target])
        following = [dag.intern(row.items()) for row in outgoing];live = preceding
    actual = 0
    for node in following: actual = dag.join(actual, node)
    want = 0
    for word in expected: want = dag.join(want, dag.singleton(word))
    assert actual == want and dag.cardinality(actual) == row['projected_words'] == len(expected)
    for method in ('join', 'subtract', 'cardinality', 'predecessor'):
        getattr(AuditLanguages, method).cache_clear()
    raw_edges.cache_clear()


def check_defect(witness, reconstruct=True):
    base = witness['base'];walk = root_cycle(base);length = witness['prefix_length']
    assert base == 1205 and length == 602
    lower = [(s[0], tuple(s[1]), tuple(s[2]), s[3]) for s in witness['lower_states']]
    bits, inputs = witness['lower_bit_word'], witness['lower_input_word']
    assert len(lower) == len(walk)+1 and len(inputs) == len(walk)
    check_bits(base, walk, bits)
    assert lower[0] in ((0, (), (0,0,1,0,0), False), (0, (), (0,0,1,1,1), False))
    changed = False
    for i, (x, bit) in enumerate(zip(inputs, bits)):
        epsilon = bit+walk[i]['state'][1]-1
        output = walk[i]['input_symbol']+(base//2)*epsilon
        assert (x, lower[i+1][2]) in raw_edges(base, lower[i][2], output)
        changed |= bool(epsilon)
        assert lower[i+1][0] == epsilon-lower[i][0]
        assert lower[i+1][1] == (lower[i][1]+(bit,))[-2:]
        assert lower[i+1][3] == changed
    assert changed and witness['lower_path_complete_and_avoids_S'] is True
    carries = list(map(tuple, witness['outer_carries']))
    assert carries[0] in ((0,0,1,0,0), (0,0,1,1,1))
    assert len(carries) == length+1 and len(witness['outer_input_prefix']) == length
    height = 0
    for i, x in enumerate(witness['outer_input_prefix']):
        assert (x, carries[i+1]) in raw_edges(base, carries[i], inputs[i])
        height = lower[i+1][0]+2*(walk[i]['state'][1]+lower[i][2][3]-1)-height
        ref = walk[i]['target_state'];r = ref[4]+ref[1]-ref[0]
        rho = carries[i+1][4]+carries[i+1][2]-carries[i+1][3]
        assert (rho-r-(base//4)*height) % (base+1) == 0
    assert witness['height'] == height == -1 and witness['reference_r'] == r == 300
    assert witness['actual_normalized_carry'] == rho == 1205
    assert witness['naive_exact_normalized_carry'] == r+(base//4)*height == -1
    assert witness['lift_quotient'] == (rho-r-(base//4)*height)//(base+1) == 1
    assert witness['outer_complete_path_asserted'] is False
    assert witness['finite_center_realizability_asserted'] is False
    if reconstruct:
        graph = filter_aligned(rebuild(base, True));graph['pattern'] = [r['input_symbol'] for r in walk]
        third, _ = compose(base, 3, graph, True, bound_table(base, 3, len(walk)))
        assert witness['complete_third_avoiding_accepting_states'] == len(third['accepting']) == 0
    raw_edges.cache_clear()


def verify(data, bindings=True):
    if bindings:
        assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3122
        assert set(data['source_hashes']) == BOUND_FILES
        for name, digest in data['source_hashes'].items(): assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    assert data['schema'] == 'odd-rigid-depth-pulses-v1'
    assert data['exact_intermediate_word_count_theorem'] == '2^q, q<=2; all stationary-positive b=1 mod4 above5'
    assert data['nonstationary_pulses_have_no_S_predecessor'] is True
    assert data['uniform_third_avoidance_emptiness_asserted'] is False
    assert data['finite_center_realizability_asserted'] is False
    assert data['ordinary_lychrel_existence_asserted'] is False
    cases = check_symbolic(data['symbolic'])
    expected = [b for b in range(9, 1002, 4) if positive_odd_base(b)]+[1205]
    assert [r['base'] for r in data['controls']] == expected
    for row in data['controls']: check_base(row)
    check_defect(data['quotient_defect_witness'])
    return {'passed': True, 'control_bases': len(expected), 'mode_cases': 28, 'constructive_cases': 12,
            'excluded_unbounded_systems': cases, 'forbidden_critical_triples': 4,
            'exact_intermediate_projection_theorem_verified': True,
            'third_avoidance_reduction_is_exact': True,
            'third_prefix_exact_lift_counterexample_verified': True,
            'uniform_temporal_depth_bound_asserted': False}


def main():
    sys.setrecursionlimit(20000)
    path = ROOT/'results/odd_rigid_depth_pulses_certificate.json.gz'
    data = json.loads(gzip.decompress(path.read_bytes()))
    result = verify(data)
    result.update(certificate_sha256=sha256(path.read_bytes()).hexdigest(), checkpoint=CHECKPOINT,
                  checkpoint_sha256=CHECKPOINT_SHA, preserved_non_overview_bindings=3122,
                  source_hashes=data['source_hashes'])
    (ROOT/'results/odd_rigid_depth_pulses_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'source_hashes'}))


if __name__ == '__main__': main()
