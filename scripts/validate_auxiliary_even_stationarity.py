"""Reconstruct Q carry graphs and exact blocks without importing the producer."""
from collections import deque
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/center_padding_checkpoint_verification.json'
CHECKPOINT_SHA = 'd16b0745cce38d2dfbd1b7d871aa47380bc08061bb2de1f874d6f41889623e62'
BOUND_FILES = {
    CHECKPOINT, 'docs/auxiliary-even-stationarity.md',
    'lychrelf/auxiliary_even_stationarity.py',
    'scripts/certify_auxiliary_even_stationarity.py',
    'scripts/validate_auxiliary_even_stationarity.py',
    'tests/test_auxiliary_even_stationarity.py',
    'lychrelf/stationary_plateau_buffers.py',
    'lychrelf/stationary_arithmetic_classification.py',
    'docs/stationary-arithmetic-classification.md',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
}


def exact_edges(base, state):
    """Eliminate s from stationarity and enumerate all sixteen inward carry bits."""
    c, d, e, f, k = state
    result = set()
    for cc, dd, ee, ff in product((0, 1), repeat=4):
        s = base*(cc+d+ee)-c-dd-e-k
        u, v = s+c-base*cc, s+dd-base*d
        a, kk = u+v+e-base*ee, u+v+ff-base*f
        if 0 <= s <= 2*base-2 and all(0 <= digit < base for digit in (u, v, a, kk)):
            assert a+k == s
            result.add((s, (cc, dd, ee, ff, kk)))
    return result


def reconstruct_graph(record):
    base = record['base']
    roots = {(0, 0, 1, 0, 0), (0, 0, 1, 1, 1)}
    found, queue, relations = set(roots), deque(roots), {}
    while queue:
        q = queue.popleft()
        relations[q] = exact_edges(base, q)
        for _, z in relations[q]:
            if z not in found:
                found.add(z)
                queue.append(z)
    states = [tuple(q) for q in record['states']]
    assert len(states) == len(set(states)) and set(states) == found
    assert {states[i] for i in record['starts']} == roots
    recorded = {q: set() for q in states}
    assert len(record['edges']) == len({tuple(edge) for edge in record['edges']})
    for source, target, symbol in record['edges']:
        assert 0 <= source < len(states) and 0 <= target < len(states)
        recorded[states[source]].add((symbol, states[target]))
    assert recorded == relations and record['complete'] is True
    # Repeated sink deletion detects cycles independently of the producer's
    # indegree/source-deletion implementation.
    surviving = set(found)
    while True:
        remaining = {q for q in surviving if any(z in surviving for _, z in relations[q])}
        if remaining == surviving:
            break
        surviving = remaining
    assert record['stationary_ray_exists'] == bool(surviving)
    return len(states), len(record['edges'])


def verify_decision(row):
    base, modulus, orbit = row['base'], row['modulus'], row['doubling_orbit']
    assert base >= 2 and base % 2 == 0 and modulus == 2*base+7
    assert orbit and orbit[0] == 10 % modulus and len(orbit) == len(set(orbit))
    assert all(0 <= value < modulus for value in orbit)
    assert all(y == 2*x % modulus for x, y in zip(orbit, orbit[1:]))
    assert not set(orbit[:-1]) & {1, modulus-1, 3, modulus-3}
    final = orbit[-1]
    if final in (1, modulus-1):
        outcome = 'critical_tail_escape'
    elif final in (3, modulus-3):
        outcome = 'obstruction'
    else:
        assert 2*final % modulus in orbit
        outcome = 'root_cycle'
    assert row['outcome'] == outcome
    assert row['stationary_ray_exists'] == (outcome != 'obstruction')
    assert row['root_return_selected'] == (outcome == 'root_cycle')


def verify_ray(record, decision):
    base = record['base']
    states, symbols, cut = [tuple(q) for q in record['states']], record['symbols'], record['cycle_start']
    assert record['ordinary_lychrel_existence_asserted'] is False
    assert record['kind'] == decision['outcome']
    assert len(states) == len(symbols)+1 and 0 <= cut < len(symbols)
    assert states[0] in ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
    assert states[cut] == states[-1] and len(set(states[:-1])) == len(states)-1
    for source, target, symbol in zip(states, states[1:], symbols):
        assert (symbol, target) in exact_edges(base, source)
    assert record['prefix'] == symbols[:cut] and record['period'] == symbols[cut:]
    assert (cut == 0) == decision['root_return_selected']
    if cut:
        assert record['period'] == [base-1]


def digits(value, width, base):
    out = []
    for _ in range(width):
        value, digit = divmod(value, base)
        out.append(digit)
    assert value == 0
    return out


def rev(value, width, base):
    result = 0
    for digit in digits(value, width, base):
        result = base*result+digit
    return result


def verify_padding(row):
    base, pattern, length = row['base'], row['pattern'], row['pair_count']
    assert length == len(pattern) and length > 0
    u = v = 0
    for symbol in pattern:
        v = base*v+symbol
    for symbol in reversed(pattern):
        u = base*u+symbol
    assert row['U'] == u and row['V'] == v
    power = base**length
    assert 0 <= u < power and 0 <= v < power
    assert u+rev(v, length, base)+1 == power+row['D']
    assert v+rev(u, length, base) == base*row['J']
    assert 0 <= row['D'] < power and 0 <= row['J'] < power
    assert [a+b for a, b in zip(digits(row['D'], length, base),
                                reversed(digits(row['J'], length, base)))] == pattern
    assert row['inner_Q_domain_required'] is True
    assert row['source_domain_equivalence_asserted'] is False
    assert row['outer_overflow_branch_classified'] is False


def replay_controls(record, paddings):
    digest, rows = sha256(), []
    for padding in paddings:
        base, pattern = padding['base'], padding['pattern']
        controls = excluded = 0
        for width in range(3):
            words = ([[]] if width == 0 else [[d] for d in range(base)] if width == 1 else
                     [[min(s, base-1), max(s-base+1, 0)] for s in range(2*base-1)])
            for word in words:
                center = sum(digit*base**i for i, digit in enumerate(word))
                first = center+rev(center, width, base)
                if first >= base**width:
                    excluded += 1
                    continue
                inner_result = first+rev(first, width, base)+1
                for split in (0, 1):
                    low = [min(s, base-1) if split == 0 else max(0, s-base+1) for s in pattern]
                    high = [s-d for s, d in zip(pattern, low)]
                    full = high+word[::-1]+low[::-1]
                    value = 0
                    for digit in full:
                        value = base*value+digit
                    n = len(full)
                    first = value+rev(value, n, base)
                    assert first < base**n
                    result = first+rev(first, n, base)+1
                    out = digits(result, n+1, base)
                    assert [out[i]+out[-i-1] for i in range(len(pattern))] == pattern
                    inner_digits = out[len(pattern):-len(pattern)]
                    assert sum(digit*base**i for i, digit in enumerate(inner_digits)) == inner_result
                    digest.update((json.dumps([base, width, center, split, value, result])+'\n').encode())
                    controls += 1
        rows.append({'base': base, 'literal_controls': controls,
                     'inner_domain_failures_excluded': excluded})
    expected = {'center_widths': [0, 1, 2], 'endpoint_splits': 2, 'rows': rows,
                'controls': sum(row['literal_controls'] for row in rows),
                'trace_digest_algorithm': 'sha256', 'trace_digest': digest.hexdigest(),
                'all_width_proof_uses_block_algebra': True}
    assert record == expected
    return {'literal_controls': expected['controls'], 'trace_digest_recomputed': True}


def symbolic_coordinate_checks():
    # Affine pairs are exact coefficients of m and one; no sampled m is used.
    n, root, g, e, obstruction = (4, 7), (2, 6), (1, 2), (3, 5), (1, 1)
    def scale(a, x): return tuple(a*t for t in x)
    def sub(x, y): return tuple(a-b for a, b in zip(x, y))
    assert sub(scale(4, root), scale(2, n)) == (0, 10)
    assert sub(scale(4, g), n) == (0, 1)
    assert sub(scale(4, e), scale(3, n)) == (0, -1)
    assert sub(scale(4, obstruction), n) == (0, -3)
    assert sub(scale(-2, root), scale(-1, n)) == (0, -5)
    return {'unbounded_affine_identities_checked': 5,
            'frozen_all_parameter_live_state_and_edge_lemmas_used': True,
            'finite_base_cutoff_used_as_proof': False}


def validate(data, controls=True, hashes=True):
    assert data['schema'] == 'auxiliary-even-stationarity-v1'
    for key in ('all_even_bases_classified', 'all_finite_centers_on_inner_domain_padding_identity'):
        assert data[key] is True
    for key in ('critical_tail_rays_used_as_arbitrary_center_buffers',
                'ordinary_lychrel_existence_asserted', 'one_fixed_finite_seed_infinite_survival_asserted',
                'finite_census_used_as_all_base_proof'):
        assert data[key] is False
    for key, value in {'criterion_start': 10, 'criterion_modulus': '2b+7',
                       'criterion_multiplier': 2, 'escape_signed_residue': 1,
                       'obstruction_signed_residue': 3,
                       'sufficient_progression': {'residue': 4, 'modulus': 10}}.items():
        assert data[key] == value
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1127
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    census = data['finite_census']
    assert census['maximum_even_base'] == 150
    bases = list(range(2, 151, 2))
    assert [r['base'] for r in census['decisions']] == bases
    assert [r['base'] for r in census['complete_graphs']] == bases
    decisions = {row['base']: row for row in census['decisions']}
    states = edges = 0
    for decision, graph in zip(census['decisions'], census['complete_graphs']):
        verify_decision(decision)
        s, e = reconstruct_graph(graph)
        states += s
        edges += e
        assert graph['stationary_ray_exists'] == decision['stationary_ray_exists']
    assert [r['base'] for r in census['rays']] == [b for b in bases if decisions[b]['stationary_ray_exists']]
    for ray in census['rays']:
        verify_ray(ray, decisions[ray['base']])
    root_rays = [ray for ray in census['rays'] if ray['cycle_start'] == 0]
    assert [row['base'] for row in census['paddings']] == [ray['base'] for ray in root_rays]
    for padding, ray in zip(census['paddings'], root_rays):
        assert padding['pattern'] == ray['period']
        verify_padding(padding)
    result = {'status': 'auxiliary_even_stationarity_independently_verified' if controls else 'auxiliary_even_stationarity_structural_checks_passed',
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': 1127, 'imports_producer_arithmetic': False,
              'symbolic_coordinate_checks': symbolic_coordinate_checks(),
              'complete_graphs': len(bases), 'states': states, 'edges': edges,
              'positive_rays': len(census['rays']), 'exact_root_paddings': len(root_rays),
              'ordinary_lychrel_existence_asserted': False,
              'one_fixed_finite_seed_infinite_survival_asserted': False}
    if controls:
        result['padding_controls'] = replay_controls(data['padding_controls'], census['paddings'])
    return result


def main():
    name = 'results/auxiliary_even_stationarity_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    result = validate(data)
    result.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/auxiliary_even_stationarity_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
