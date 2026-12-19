"""Validate new boundary-fiber and arithmetic-gap derivations locally.

This does not replay old tail scans or assert seed reachability.
"""
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_pulse_root_window import decode_reference
from scripts.validate_odd_single_critical_depth import integer_columns

CHECKPOINT = 'results/root_window_checkpoint_verification.json'
CHECKPOINT_SHA = '9c498b82c2fe2c9840716b75820343c7bc33fe669e498ea101708c5fdbd1d80e'
REPORT = 'results/odd_pulse_boundary_contact_constraints_validation.json'


def rho(row):
    return row[4]+row[2]-row[3]


def complement(m, row):
    return tuple(1-x for x in row[:4])+(2*m-row[4],)


def reference(m, w, parity):
    modulus = 4*m+9
    c, d, r = decode_reference(m, w)
    _, D, following = decode_reference(m, -2*w % modulus)
    if not (1 <= r < 2*m and 1 <= following < 2*m):
        raise ValueError('strictly interior reference endpoints required')
    C = (3*m+1-m*d-r-c-D if parity == 0
         else m-1-r+(3*m+2)*d)
    return C, c, d, D


def delta(parity, c, d, D, beta):
    return (1-2*c+13*d-4*D-9*beta if parity == 0
            else 11+2*c-15*d-9*beta)


def expected_boundary_edges(m):
    base = 2*m+1
    edges = set()
    for a, d in product((0, 1), repeat=2):
        if (a, d) != (1, 0):
            for F in (0, 1):
                edges.add(((a, d, 0, 0, 0), 0, base*d-a,
                           (d, a, 0, F, F)))
        edges.add(((a, d, 1, 1, 0), 0, m-a+base*d,
                   (d, a, 1, 1, 0)))
        if a != d:
            edges.add(((a, d, 1, 1, 0), 0, 2*m, (a, d, 1, 1, 0)))
        if (a, d) != (0, 1):
            for F in (0, 1):
                edges.add(((a, d, 0, 1, 0), 2*m-1, 2*m-a+base*d,
                           (d, a, 1, F, 2*m-1+F)))
        edges.add(((a, d, 0, 1, 1), base, m-a+base*d,
                   (d, a, 0, 1, 0)))
        if a != d:
            edges.add(((a, d, 0, 1, 1), base, 2*m, (a, d, 0, 1, 0)))
    edges |= {(complement(m, source), 4*m-y, 4*m-x, complement(m, target))
              for source, y, x, target in list(edges)}
    return edges


def boundary_controls():
    counts = {'raw_boundary_edges': 0, 'reference_columns': 0,
              'extreme_reference_columns': 0}
    controls = []
    for m in (27, 31, 35, 43):
        base, modulus = 2*m+1, 4*m+9
        boundaries = {-1, 0, 2*m, base}
        actual = set()
        outputs = {0, 2*m-1, base, 4*m}
        for a, d, e, f in product((0, 1), repeat=4):
            for value in boundaries:
                pending = value-e+f
                if not 0 <= pending < base:
                    continue
                source = (a, d, e, f, pending)
                # Check every inner-alphabet output, not only the four candidates.
                for y in range(4*m+1):
                    if y == 2*m:
                        continue
                    for x, target in integer_columns(base, source, y):
                        if rho(target) in boundaries:
                            assert y in outputs
                            actual.add((source, y, x, target))
        assert actual == expected_boundary_edges(m)
        counts['raw_boundary_edges'] += len(actual)
        records = []
        inv4 = pow(4, -1, modulus)
        expected = {
            (0, m-1, 5*inv4 % modulus),
            (0, base, -5*inv4 % modulus),
            (1, 0, -5*inv4 % modulus),
            (1, 0, -7*inv4 % modulus),
            (1, 3*m, 5*inv4 % modulus),
            (1, 3*m, 7*inv4 % modulus),
        }
        observed = set()
        for parity in (0, 1):
            for w in range(modulus):
                try:
                    C, c, d, D = reference(m, w, parity)
                except ValueError:
                    continue
                counts['reference_columns'] += 1
                assert C in range(m) or C in range(base, 3*m+1)
                if C in (0, m-1, base, 3*m):
                    observed.add((parity, C, w))
                for beta in (0, 1):
                    error = delta(parity, c, d, D, beta)
                    assert abs(error) <= (14 if parity == 0 else 13)
                    assert (4*(C+beta*m)+4*w-error+18) % modulus == 0
        assert observed == expected
        counts['extreme_reference_columns'] += len(observed)
        records = sorted(observed)
        controls.append({'m': m, 'complete_boundary_edge_count': len(actual),
                         'extreme_reference_columns': records})
        integer_columns.cache_clear()
    return counts, controls


def gap_controls():
    counts = {'raw_edges': 0, 'short_gap_certificates': 0,
              'ordinary_boundary_intermediate_states': 0}
    examples = {}
    for m in (27, 31, 35, 43):
        base, modulus = 2*m+1, 4*m+9
        for start_parity in (0, 1):
            for start_w in range(modulus):
                for start_rho in (-1, base):
                    e, f, pending = ((0, 1, 0) if start_rho == -1
                                     else (1, 0, 2*m))
                    start_q = 5 if start_rho == -1 else -5
                    frontier = {((a, d, e, f, pending), 0)
                                for a, d in product((0, 1), repeat=2)}
                    for depth in range(1, 7):
                        parity = (start_parity+depth-1) % 2
                        w = start_w*pow(-2, depth-1, modulus) % modulus
                        try:
                            C, c, d, D = reference(m, w, parity)
                        except ValueError:
                            break
                        following = set()
                        for source, H in frontier:
                            for beta in (0, 1):
                                error = delta(parity, c, d, D, beta)
                                next_H = -H+error
                                for _, target in integer_columns(base, source, C+beta*m):
                                    z = target[2]-source[3]
                                    q, qq = 4*rho(source)+9, 4*rho(target)+9
                                    assert (qq+q+4*w-error+10*z) % modulus == 0
                                    counts['raw_edges'] += 1
                                    if rho(target) in (-1, base):
                                        assert depth >= 2
                                        end_q = 5 if rho(target) == -1 else -5
                                        assert end_q == -5*z
                                        A = -(-1)**depth*end_q-start_q-(-1)**depth*next_H
                                        assert abs(A) <= 14*depth+10
                                        assert (4*(2**depth-1)*start_w-A) % modulus == 0
                                        counts['short_gap_certificates'] += 1
                                        examples.setdefault(depth, {'m': m, 'starting_parity': start_parity,
                                                                    'starting_coordinate': start_w,
                                                                    'starting_rho': start_rho,
                                                                    'final_rho': rho(target), 'A': A})
                                    else:
                                        assert z == 0
                                        counts['ordinary_boundary_intermediate_states'] += rho(target) in (0, 2*m)
                                        following.add((target, next_H))
                        frontier = following
                        if not frontier:
                            break
        integer_columns.cache_clear()
    assert set(examples) == set(range(2, 7))
    return counts, examples


def prime_power_mass(K, exponent):
    p = 6661
    total = 14*K*K+35*K-49
    power = 1
    for _ in range(exponent):
        divisor = 2220*power
        u = K//divisor
        if not u:
            break
        total += (p-1)*power*(14*divisor*u*(u+1)+21*u)
        power *= p
    return total


def cube_root(value):
    lo, hi = 0, 1
    while hi**3 <= value:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 <= value:
            lo = mid
        else:
            hi = mid
    return lo


def arithmetic_controls():
    p = 6661
    assert all(p % divisor for divisor in range(2, 82))
    assert pow(2, 2220, p) == 1
    assert all(pow(2, 2220//q, p) != 1 for q in (2, 3, 5, 37))
    assert (pow(2, 2220, p*p)-1)//p == 1751
    checked = 0
    for exponent in (1, 2, 3):
        modulus = p**exponent
        for K in (1, 2, 17, 2219, 2220, 2221, 4440, 7000):
            expected = sum((28*k+21)*gcd(pow(2, k, modulus)-1, modulus)
                           for k in range(2, K+1))
            assert prime_power_mass(K, exponent) == expected
            checked += 1
    horizons = []
    for exponent in (1, 5, 9, 13):
        u = p**(exponent-1)
        n = 1110*u-4
        root = cube_root(n)
        # Several explicit candidates improve constants; each is independently valid.
        candidates = {1, root}
        for divisor in (2, 3, 4, 5, 6, 8, 12, 16):
            candidates.add(max(1, root//divisor))
        K, bound = min(((K, 1+prime_power_mass(K, exponent)+n//(K+1))
                        for K in candidates), key=lambda pair: pair[1])
        horizons.append({'exponent': exponent, 'modulus': p**exponent,
                         'column_horizon': n, 'K': K,
                         'gap_count_bound': bound, 'previous_signed_bound': n//3,
                         'combined_signed_bound': min(bound, n//3),
                         'tail_survival_asserted': False})
    return {'direct_mass_checks': checked, 'prime': p, 'order': 2220,
            'lifting_coefficient': 1751, 'prime_power_horizon_bounds': horizons}


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    boundary_counts, boundary_records = boundary_controls()
    gap_counts, gap_examples = gap_controls()
    arithmetic = arithmetic_controls()
    sources = ('docs/odd-pulse-boundary-contact-constraints.md',
               'scripts/validate_odd_pulse_boundary_contact_constraints.py',
               'lychrelf/odd_pulse_root_window.py',
               'scripts/validate_odd_single_critical_depth.py',
               'docs/odd-pulse-lifted-memory.md',
               'docs/odd-pulse-critical-root-cocycle.md',
               'docs/odd-pulse-root-window.md')
    result = {'status': 'boundary_classification_and_sublinear_gap_bound_verified',
              'summary': {**boundary_counts, **gap_counts,
                          'direct_prime_power_mass_checks': arithmetic['direct_mass_checks']},
              'boundary_controls': boundary_records, 'gap_examples': gap_examples,
              'arithmetic_controls': arithmetic,
              'starting_checkpoint': {'path': CHECKPOINT, 'sha256': CHECKPOINT_SHA},
              'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest()
                                for name in sources},
              'ordinary_boundaries_allowed_between_exceptional_visits': True,
              'scalar_post_boundary_existence_assumed': False,
              'uniform_odd_base_extinction_asserted': False,
              'ordinary_lychrel_existence_asserted': False}
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], **result['summary']}))


if __name__ == '__main__':
    main()
