"""Rebuild complete second-preimage controls independently from raw columns."""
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
from scripts.validate_odd_repeated_preimage_strips import rebuild, raw_edges, word_count, verify_witness

CHECKPOINT = 'results/recurrence_checkpoint_verification.json'
CHECKPOINT_SHA = '03a54a053f2753ef27956b10c388971f9250686c4578aab99c2a013be6db6c36'
CERTIFICATE = 'results/odd_live_preimage_strips_certificate.json.gz'
BOUND_FILES = {CHECKPOINT, 'docs/odd-live-preimage-strips.md',
    'lychrelf/odd_live_preimage_strips.py',
    'scripts/certify_odd_live_preimage_strips.py',
    'scripts/validate_odd_live_preimage_strips.py',
    'tests/test_odd_live_preimage_strips.py',
    'docs/odd-repeated-preimage-strips.md', 'docs/odd-stationary-preimages.md',
    'lychrelf/odd_repeated_preimage_strips.py',
    'lychrelf/auxiliary_stationary_rays.py', 'lychrelf/critical_odd_growth.py',
    'scripts/validate_odd_repeated_preimage_strips.py',
    'scripts/validate_critical_odd_growth.py',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py'}


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def filter_aligned(graph):
    """Remove switched edges and then recompute reachable layers."""
    layers, edges = [graph['layers'][0]], []
    old_to_new = {i: i for i in range(len(layers[0]))}
    for phase, original in enumerate(graph['edges']):
        kept = []
        for source, symbol, bit, target in original:
            if source not in old_to_new:
                continue
            old = graph['layers'][phase][source][2]
            new = graph['layers'][phase+1][target][2]
            if old[3] == new[2]:
                kept.append((source, symbol, bit, target))
        indices = sorted({target for _, _, _, target in kept})
        following = {old: new for new, old in enumerate(indices)}
        layers.append([graph['layers'][phase+1][i] for i in indices])
        edges.append(sorted((old_to_new[source], symbol, bit, following[target])
                            for source, symbol, bit, target in kept))
        old_to_new = following
    return {'layers': layers, 'edges': edges,
            'accepting': [old_to_new[i] for i in graph['accepting'] if i in old_to_new]}


def check_dead_inequalities(rows):
    expected = []
    def add(*terms):
        return tuple(sum(term[i] for term in terms) for i in (0, 1))
    def scale(factor, term):
        return tuple(factor*x for x in term)
    for q, c, dd, bit in product((-1, 1), (0, 1), (0, 1), (0, 1)):
        d = int(q == -1)
        k = (1, c if d else c-1)
        s = add(scale(1+d, (2, 1)), scale(-1, k), (0, -1-dd))
        y = add(s, (bit+d-1, 0))
        pending = (0, 0) if d else (2, 0)
        low = add(y, scale(-1, pending))
        violation = add(low, (-2, 0)) if d else scale(-1, low)
        slope, intercept = violation
        assert slope >= 0 and 2*slope+intercept > 0
        expected.append([q, c, dd, bit, slope, intercept])
    assert rows == expected
    return len(expected)


def check_switch_edges(base, graph):
    switches = complete = 0
    for phase, edges in enumerate(graph['edges']):
        next_sources = {edge[0] for edge in graph['edges'][phase+1]} if phase+1 < len(graph['edges']) else set()
        for source, _, _, target in edges:
            old = graph['layers'][phase][source][2]
            new = graph['layers'][phase+1][target][2]
            if old[3] == new[2]:
                continue
            switches += 1
            assert target not in next_sources
            if phase+1 == len(graph['edges']) and target in graph['accepting']:
                assert base == 5
                complete += 1
    return switches, complete


def verify_base(row):
    base = row['base']
    walk = root_cycle(base)
    assert row['pair_count'] == len(walk)
    m, modulus = base//2, 2*base+7
    landmarks = []
    for phase, reference in enumerate(walk):
        c, d, _, _, k = reference['state']
        if k+d-c in (0, m, 2*m):
            code = 4*reference['coordinate'] % modulus
            assert code in {sign*x % modulus for sign in (-1, 1) for x in (3, 6)}
            landmarks.append([phase, code])
    assert row['first_switch_landmarks'] == landmarks and len(landmarks) <= 4
    assert len(landmarks) == 2*sum(reference['second_sum'] == base-1 for reference in walk)
    assert len(row['controls']) == 2
    for avoid, control in zip((False, True), row['controls']):
        original = rebuild(base, avoid)
        graph = filter_aligned(original)
        switches, complete = check_switch_edges(base, original)
        actual = word_count(base, graph)
        full = word_count(base, original)
        assert actual == full if base > 5 else actual < full
        measured = {
            'avoid_stationary_intermediate': avoid,
            'states': sum(map(len, graph['layers'])),
            'edges': sum(map(len, graph['edges'])),
            'maximum_layer_states': max(map(len, graph['layers'])),
            'accepted_words': actual, 'unrestricted_accepted_words': full,
            'removed_second_switch_edges': switches,
            'accepted_final_second_switch_edges': complete,
            'graph_sha256': sha256(encode(graph)).hexdigest(),
        }
        if base == 5:
            witness = control['final_switch_witness']
            assert witness is not None and witness['switch_phase'] == len(walk)-1
            verify_witness(base, avoid, original, 'second', witness)
            measured['final_switch_witness'] = witness
        assert control == measured
        assert control['maximum_layer_states'] <= (320 if avoid else 160)
        for phase, layer in enumerate(graph['layers']):
            reference = walk[phase % len(walk)]['state']
            r = reference[4]+reference[1]-reference[0]
            for h, _, (_, _, e, f, p), _ in layer:
                assert p+e-f == r+m*h and h in (-1, 0, 1)
        for phase, edges in enumerate(graph['edges']):
            code = 4*walk[phase]['target_coordinate'] % modulus
            for source, _, _, target in edges:
                old = graph['layers'][phase][source][2]
                new = graph['layers'][phase+1][target][2]
                assert new[2] == old[3]
                if new[0] != old[1]:
                    assert code in {sign*x % modulus for sign in (-1, 1) for x in (3, 6)}
    raw_edges.cache_clear()


def verify(data, bindings=True):
    if bindings:
        assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1351
        assert set(data['source_hashes']) == BOUND_FILES
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    assert data['schema'] == 'odd-live-preimage-strips-v1'
    assert data['second_switch_has_no_successor_all_qualifying_bases'] is True
    assert data['complete_second_switch_exception_base'] == 5
    assert data['exact_integer_strip_for_all_qualifying_bases_above_five'] is True
    assert data['first_switch_landmark_bound_above_five'] == 4
    assert data['phase_state_bound_above_five'] == 160
    assert data['avoidance_phase_state_bound_above_five'] == 320
    assert data['candidate_carry_height_bound'] == 40
    for name in ('arbitrary_inverse_depth_asserted', 'finite_center_realizability_asserted',
                 'ordinary_lychrel_existence_asserted', 'all_base_conclusion_from_finite_sampling'):
        assert data[name] is False
    inequalities = check_dead_inequalities(data['dead_endpoint_inequalities'])
    expected = [b for b in range(5, data['maximum_control_base']+1, 2) if positive_odd_base(b)]
    assert [row['base'] for row in data['bases']] == expected
    for row in data['bases']:
        verify_base(row)
    return {'status': 'odd_live_preimage_strips_independently_verified',
            'control_bases': len(expected), 'complete_graphs': 2*len(expected),
            'unbounded_dead_endpoint_inequalities': inequalities,
            'maximum_observed_layer_states': max(c['maximum_layer_states']
                for row in data['bases'] for c in row['controls']),
            'all_base_conclusion_from_finite_sampling': False}


def main():
    sys.setrecursionlimit(10000)
    data = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    report = verify(data)
    report.update(certificate=CERTIFICATE,
                  certificate_sha256=sha256((ROOT/CERTIFICATE).read_bytes()).hexdigest(),
                  checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                  preserved_non_overview_bindings=1351, source_hashes=data['source_hashes'])
    (ROOT/'results/odd_live_preimage_strips_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: value for key, value in report.items() if key != 'source_hashes'}))


if __name__ == '__main__':
    main()
