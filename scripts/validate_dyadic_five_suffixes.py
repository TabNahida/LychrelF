"""Independent five-edge verification using raw columns and convex support.

No arithmetic is imported from the five-edge producer, convex-envelope
module, or packed-support implementation. The latter has its own separately
bound independent validation report.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import gzip
import json
from math import gcd, isqrt
from pathlib import Path

import validate_dyadic_four_suffixes as raw

ROOT = Path(__file__).resolve().parents[1]


def read(name):
    path = ROOT/name
    data = path.read_bytes()
    return json.loads(gzip.decompress(data) if name.endswith('.gz') else data)


def source_map(report):
    mapping = report['sources_sha256']
    for name, expected in mapping.items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    return len(mapping)


def check_envelope(form, increments, saved):
    a, c, d0, e0 = form
    polygon = list(map(tuple, saved['polygon']))
    assert len(polygon) >= 3 and len(set(polygon)) == len(polygon)
    edges = list(zip(polygon, polygon[1:]+polygon[:1]))
    for i, ((x1, y1), (x2, y2)) in enumerate(edges):
        dx, dy = x2-x1, y2-y1
        x3, y3 = polygon[(i+2) % len(polygon)]
        assert dx*(y3-y2)-dy*(x3-x2) > 0
        # Exact minimum of the supporting linear functional over every
        # Boolean assignment. This proves containment without a hull routine.
        constant = dx*y1-dy*x1
        lower = dx*e0-dy*d0 + sum(min(0, dx*v-dy*u) for u, v in increments)
        assert lower >= constant
    low_d = d0+sum(min(0, u) for u, _ in increments)
    high_d = d0+sum(max(0, u) for u, _ in increments)
    assert min(d for d, _ in polygon) == low_d
    assert max(d for d, _ in polygon) == high_d
    step = gcd(*(u for u, _ in increments))
    assert step == saved['d_lattice_step'] == 4
    assert (low_d-d0) % step == 0
    # The weaker modulus-three congruence suffices for the envelope.
    assert (d0+e0) % 3 == 0 and all((u+v) % 3 == 0 for u, v in increments)
    h, shift = 4*a*a+2*a*c+4*c*c, 2*a+8*c
    assert (h, shift) == (saved['H'], saved['linear_shift'])
    bounds = {row[0]: row for row in saved['bounded_columns']}
    assert len(bounds) == len(saved['bounded_columns'])
    actual_nonpositive, positive_columns = [], []
    for d in range(low_d, high_d+1, step):
        lower, upper = [], []
        for (x1, y1), (x2, y2) in edges:
            dx, dy = x2-x1, y2-y1
            numerator = dx*y1-dy*x1+dy*d
            if dx > 0:
                lower.append(Fraction(numerator, dx))
            elif dx < 0:
                upper.append(Fraction(numerator, dx))
            else:
                assert -dy*d >= -dy*x1
        lo, hi = max(lower), min(upper)
        lo, hi = -((-lo.numerator)//lo.denominator), hi.numerator//hi.denominator
        lo += (-d-lo) % 3
        hi -= (d+hi) % 3
        if lo > hi:
            continue
        j = 15*d+shift
        if j*j <= h:
            actual_nonpositive.append([d, lo, hi])
            assert d not in bounds
            continue
        positive_columns.append(d)
        row = bounds[d]
        assert row[1:3] == [lo, hi]
        boundary = row[3]+1
        assert boundary >= 2
        k = 15*(lo if j > 0 else hi)-shift
        qa, qb, qc = 8*(j*j-h), 16*j*k-29*h, 8*k*k-38*h
        assert j*(j*boundary+k) > 0
        assert qa*boundary*boundary+qb*boundary+qc > 0
        assert 2*qa*boundary+qb > 0
    assert set(bounds) == set(positive_columns)
    assert saved['nonpositive_columns'] == actual_nonpositive
    assert saved['maximum_base'] == max(row[3] for row in bounds.values())
    assert saved['exact_support_claimed'] is False
    return len(bounds), len(actual_nonpositive)


def factor_primes(limit):
    # Trial division of the small potential factors is independent of the
    # producer's Eratosthenes bytearray. The final factorization is exact.
    primes = []
    for value in range(2, limit+1):
        if all(value % p for p in primes if p*p <= value):
            primes.append(value)
    return primes


@lru_cache(None)
def divisor_targets(value):
    rest, factors = value, []
    for p in PRIMES:
        if p*p > rest:
            break
        exponent = 0
        while rest % p == 0:
            rest //= p
            exponent += 1
        if exponent:
            factors.append((p, exponent))
    if rest > 1:
        factors.append((rest, 1))
    reconstructed = 1
    positive = [1]
    for p, exponent in factors:
        reconstructed *= p**exponent
        positive = [d*p**j for d in positive for j in range(exponent+1)]
    assert reconstructed == value
    return tuple(sorted(sign*d for d in positive for sign in (-1, 1)))


def main():
    global PRIMES
    name = 'results/dyadic_five_suffixes.json.gz'
    data = read(name)
    assert data['status'] == 'all_index_five_edge_suffix_classification_certified'
    assert data['suffix_length'] == 5
    assert data['hierarchy_index_cutoff'] is None and data['base_cutoff'] is None
    bindings = source_map(data)
    packed = read('results/suffix_band_compression.json.gz')
    packed_validation = read('results/suffix_band_compression_validation.json')
    assert packed['status'] == 'exact_five_edge_conic_band_compression_certified'
    assert packed_validation['status'] == 'independent_full_band_support_checks_passed'
    bindings += source_map(packed) + source_map(packed_validation)
    bands = {batch['parity']: batch for batch in packed['batches'] if batch['length'] == 5}
    largest_z = max(row[2] for batch in data['batches'] for row in batch['conic_rows'])
    assert isqrt(largest_z) <= data['budgets']['trial_prime_limit'] == 100000
    PRIMES = factor_primes(isqrt(largest_z))
    orbits, residues = data['complete_modular_orbits'], []
    used_orbit_ids = set()
    for orbit in orbits:
        p, states = orbit['modulus'], orbit['states']
        assert p in data['budgets']['attempted_moduli']
        assert 0 < len(states) <= 10000 and len(set(map(tuple, states))) == len(states)
        assert orbit['closing_state'] == states[0]
        for before, after in zip(states, states[1:]+states[:1]):
            assert len(before) == 3 and all(0 <= x < p for x in before)
            assert after == [before[1], before[2], (64*before[0]+12*before[1]-3*before[2]) % p]
        residues.append({state[0] for state in states})
    targets_total = anchor_total = band_forms = band_multiplicity = 0
    candidates, numeric_pairs, used_indices = [], set(), set()
    envelope_checks = []
    for batch, parity in zip(data['batches'], ('odd', 'even')):
        assert (batch['length'], batch['parity']) == (5, parity)
        cells, form, increments = raw.symbolic_columns(5, parity)
        assert batch['baseline'] == list(form) == bands[parity]['baseline']
        assert batch['increments'] == [list(row) for row in increments]
        assert len(cells) == (34 if parity == 'odd' else 30)
        envelope = batch['envelope']
        counts = check_envelope(form, increments, envelope)
        assert envelope['maximum_base'] == (5580 if parity == 'odd' else 2127)
        envelope_checks.append({'parity': parity, 'positive_columns': counts[0],
                                'nonpositive_columns': counts[1],
                                'maximum_base': envelope['maximum_base']})
        limits = [[b, raw.chain_limit(b)] for b in range(2, envelope['maximum_base']+1, 16)]
        assert limits == batch['bounded_base_chain_limits']
        for b, maximum in limits:
            numeric_pairs.update((n, b) for n in range(maximum+1))
        rows = bands[parity]['rows']
        assert len(batch['conic_rows']) == len(rows) == batch['band_forms']
        assert sum(row[2] for row in rows) == batch['band_word_multiplicity']
        assert {row[0] for row in rows} == {row[0] for row in envelope['nonpositive_columns']}
        band_forms += len(rows)
        band_multiplicity += sum(row[2] for row in rows)
        a, c = form[:2]
        values_by_d = {}
        for d in {row[0] for row in rows}:
            pairs = raw.initial_pairs((a, c, d, 0))
            assert gcd(*(row[0] for row in pairs)) == 1
            values_by_d[d] = raw.extend_pairs(pairs, -12, 18)
        for source, record in zip(rows, batch['conic_rows']):
            d, e, count = source
            assert record[:2] == [d, e]
            _, _, z, exclusion, hits = record
            coefficient = (a, c, d, e)
            polynomial, conic = raw.norm_and_conic(coefficient)
            assert polynomial[0] <= 0
            assert (a % 3, c % 3, (d+e) % 3) == (2, 1, 0)
            constant = abs(conic[-1])
            assert constant and constant % 3
            while constant % 2 == 0:
                constant //= 2
            assert constant == z
            targets = set(divisor_targets(z))
            targets_total += len(targets)
            cvalues = values_by_d[d]
            anchors = {int(pair[0]): n for n, pair in cvalues.items() if pair[0].denominator == 1}
            assert hits == [[target, anchors[target]] for target in sorted(targets) if target in anchors]
            assert len(anchors) == sum(pair[0].denominator == 1 for pair in cvalues.values())
            for target, anchor in hits:
                assert cvalues[anchor][0] == target
                used_indices.add(anchor)
                anchor_total += 1
                if anchor >= 0:
                    pair = raw.extend_pairs(raw.initial_pairs(coefficient), 0, max(2, anchor))[anchor]
                    candidate = raw.admissible_candidate(pair, anchor)
                    if candidate is not None:
                        candidates.append([parity, d, e, count, *candidate])
                        numeric_pairs.add(tuple(candidate))
                targets.remove(target)
            initial = [cvalues[n][0] for n in range(3)]
            assert len(exclusion) == len(set(exclusion))
            for orbit_id in exclusion:
                used_orbit_ids.add(orbit_id)
                orbit = orbits[orbit_id]
                p = orbit['modulus']
                assert orbit['states'][0] == [int(value) % p for value in initial]
                following = {target for target in targets if target % p in residues[orbit_id]}
                assert following < targets
                targets = following
            assert not targets
    assert len(data['batches']) == 2
    assert used_orbit_ids == set(range(len(orbits)))
    assert sorted(candidates) == data['numeric_candidate_forms']
    assert sorted(numeric_pairs) == [(row['n'], row['base']) for row in data['numeric_frontiers']]
    for row in data['numeric_frontiers']:
        assert row['length'] == 5
        raw.numeric_frontier(row)
        assert all(layer['edges'] == layer['states'] for layer in row['layers'])
    accepted = [case for row in data['numeric_frontiers'] for case in row['accepted']]
    assert accepted == data['accepted']
    assert [(r['n'], r['base'], r['parity'], r['integer_witness']['width']) for r in accepted] == [
        (0, 2, 'odd', 13), (0, 2, 'odd', 13), (0, 27026, 'odd', 13),
        (1, 2, 'odd', 15), (1, 2, 'even', 14), (1, 2, 'odd', 15)]
    previous = read('results/dyadic_four_suffixes.json.gz')
    bindings += source_map(previous)
    raw.verify_short_prerequisite()
    for row in previous['new_accepted']:
        raw.verify_witness(row['integer_witness'], row['n'], row['suffix'], row['parity'])
    inherited = read('results/dyadic_short_suffixes.json')['accepted']
    unique_cores = {(row['integer_witness']['base'], row['integer_witness']['width'], row['integer_witness']['value'])
                    for row in accepted+previous['new_accepted']+inherited}
    assert Counter(base for base, _, _ in unique_cores) == {2: 8, 27026: 1}
    special = data['last_modular_exception']
    assert special['form'] == [1451, 3346, -2494, 11689]
    assert special['targets_before'] == special['targets_after'] == [-45329225]
    retention = special['retaining_orbit']
    p, states = retention['modulus'], retention['states']
    assert p == 149 and len(states) == len(set(map(tuple, states))) == 1850
    assert retention['closing_state'] == states[0]
    assert states[0] == [x % p for x in (-4993, -59561, 1455)]
    for before, after in zip(states, states[1:]+states[:1]):
        assert after == [before[1], before[2], (64*before[0]+12*before[1]-3*before[2]) % p]
    assert -45329225 % p in {state[0] for state in states}
    totals = {'band_forms': band_forms, 'band_word_multiplicity': band_multiplicity,
              'all_word_parity_assignments': 2**34+2**30,
              'signed_divisor_targets': targets_total, 'exact_anchor_hits': anchor_total,
              'used_anchor_indices': sorted(used_indices), 'complete_modular_orbits': len(orbits),
              'complete_modular_states': sum(len(row['states']) for row in orbits),
              'numeric_candidate_forms': len(candidates), 'numeric_frontiers': len(numeric_pairs),
              'numeric_layers': sum(len(row['layers']) for row in data['numeric_frontiers']),
              'numeric_states': sum(layer['states'] for row in data['numeric_frontiers'] for layer in row['layers']),
              'merged_numeric_histories': 0, 'five_edge_acceptances': len(accepted)}
    assert totals == data['totals']
    assert data['budgets']['anchor_probe_range'] == [-12, 18]
    assert data['budgets']['modular_orbit_cap'] == 10000
    assert data['budgets']['numeric_frontier_cap'] is None and data['budgets']['no_incomplete_orbit_used']
    sources = [name, 'scripts/validate_dyadic_five_suffixes.py',
               'scripts/validate_dyadic_four_suffixes.py',
               'results/suffix_band_compression_validation.json',
               'results/dyadic_index_isometry_validation.json']
    report = {'status': 'independent_all_index_five_edge_suffix_checks_passed',
              'imports_five_edge_producer_or_envelope_or_packed_implementation': False,
              'envelopes_checked_by_support_halfplanes': envelope_checks,
              'source_bindings_checked': bindings, **totals,
              'distinct_binary_cores_through_five_edges': 8,
              'distinct_nonbinary_cores_through_five_edges': 1,
              'scope': 'The packed-support package is a separately independently validated prerequisite. All positive column bounds, retained conics, targets, anchors, modular states, numeric frontiers, and accepted core witnesses are checked here. All bases and hierarchy indices are covered, with suffix length fixed at five.',
              'sources_sha256': {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}}
    (ROOT/'results/dyadic_five_suffixes_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'sources_sha256'}, indent=2))


if __name__ == '__main__':
    main()
