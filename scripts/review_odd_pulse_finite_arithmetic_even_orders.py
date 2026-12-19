#!/usr/bin/env python3
"""Independently reconstruct bounded even-root arithmetic and local certificates."""

from fractions import Fraction
from hashlib import sha256
import json
from math import ceil, floor, gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/residual_pulse_checkpoint_verification.json'
BASELINE_SHA = 'b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84'
NOTE = 'docs/odd-pulse-finite-arithmetic-even-orders-review.md'
SCRIPT = 'scripts/review_odd_pulse_finite_arithmetic_even_orders.py'
REPORT = 'results/odd_pulse_finite_arithmetic_even_orders_independent_review.json'
AUTHOR = 'results/odd_pulse_finite_arithmetic_even_orders.json'
ODD = 'results/odd-pulse-residual-arithmetic-controls.json'
COVER = 'results/odd-pulse-finite-cover-review.json'


def digest(path):
    return sha256((ROOT / path).read_bytes()).hexdigest()


def preserve_baseline():
    assert digest(BASELINE) == BASELINE_SHA
    data = json.loads((ROOT / BASELINE).read_text())
    bindings = []
    for key, value in data.items():
        if key.endswith('_sha256') and isinstance(value, dict) and key != 'overview_documents_sha256':
            bindings.extend(value.items())
    for key in ('baseline', 'paper', 'integration_audit'):
        bindings.append((data[key], data[key + '_sha256']))
    assert len(bindings) == 2216 and len({path for path, _ in bindings}) == 2201
    for path, expected in bindings:
        assert digest(path) == expected, path


def sieve(limit):
    flags = bytearray(b'\x01') * (limit + 1)
    flags[0:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p:limit + 1:p] = b'\x00' * ((limit - p * p) // p + 1)
    return [p for p, prime in enumerate(flags) if prime]


PRIMES = sieve(250000)


def factor_completely(value):
    """Divide by proved sieve primes until one remains; no residual-prime guess."""
    remaining = value
    factors = {}
    for prime in PRIMES:
        if remaining == 1:
            break
        exponent = 0
        while remaining % prime == 0:
            remaining //= prime
            exponent += 1
        if exponent:
            factors[str(prime)] = exponent
    assert remaining == 1, ('sieve range did not complete factorization', value, remaining)
    product = 1
    for prime, exponent in factors.items():
        product *= int(prime) ** exponent
    assert product == value
    return factors


def all_divisors(factors):
    items = list(factors.items())

    def descend(position, value):
        if position == len(items):
            yield value
            return
        prime, exponent = items[position]
        for _ in range(exponent + 1):
            yield from descend(position + 1, value)
            value *= int(prime)

    return sorted(descend(0, 1))


def direct_cycle(modulus, bound):
    """Measure the order by first return to one, even for rejected candidates."""
    logarithms = {}
    value = 1
    while value not in logarithms:
        logarithms[value] = len(logarithms)
        assert len(logarithms) <= bound
        value = (modulus - 2) * value % modulus
    assert value == 1 and bound % len(logarithms) == 0
    return logarithms


def reconstruct_classification():
    counts = dict(gcds=0, nontrivial=0, divisors=0, congruence=0,
                  exact_order=0, even_root=0, positive=0)
    gcd_rows, dispositions, accepted, all_gcds = [], [], [], []
    measured_orders, support = [], set()
    power4, power9, power25, power3, power5 = 4, 9, 25, 3, 5
    for h in range(1, 2002, 2):
        G = gcd(power4 + 1, power9 + power25)
        assert power9 == power3 * power3 and power25 == power5 * power5
        assert gcd(G, 30) == 1
        assert gcd(G, gcd(power4 + 1, power3 - power5)) == 1
        assert gcd(G, gcd(power4 + 1, power3 + power5)) == 1
        counts['gcds'] += 1
        all_gcds.append({'h': h, 'gcd': G})
        if G > 1:
            counts['nontrivial'] += 1
            factors = factor_completely(G)
            support.update(map(int, factors))
            gcd_rows.append({'h': h, 'gcd': G, 'factors': factors})
            for N in all_divisors(factors):
                counts['divisors'] += 1
                if N <= 9 or N % 16 != 5:
                    continue
                counts['congruence'] += 1
                L = 4 * h
                H = direct_cycle(N, L)
                order = len(H)
                assert H[N - 1] == order // 2
                measured_orders.append({'N': N, 'h': h, 'measured_order': order})
                row = {'N': N, 'h': h}
                if order != L:
                    bad = [int(p) for p in factor_completely(L) if (L // int(p)) % order == 0]
                    assert bad
                    row.update(status='proper_divisor_order', obstructing_prime_divisors=bad)
                else:
                    counts['exact_order'] += 1
                    exponent = H.get(3 * pow(5, -1, N) % N)
                    if exponent is None or exponent % 2 == 0:
                        row.update(status='ratio_logarithm_not_odd', exponent=exponent)
                    else:
                        counts['even_root'] += 1
                        if 5 in H:
                            row.update(status='stationary_positivity_fails', exponent=exponent,
                                       five_exponent=H[5])
                        else:
                            counts['positive'] += 1
                            row.update(status='accepted', exponent=exponent)
                            accepted.append({'N': N, 'L': L, 'exponent': exponent,
                                             'factors': factor_completely(N)})
                dispositions.append(row)
        power4 *= 16
        power9 *= 81
        power25 *= 625
        power3 *= 9
        power5 *= 25
    accepted.sort(key=lambda row: row['N'])
    classification = dict(order_bound=8004, h_bound=2001, counts=counts, accepted=accepted,
                          gcd_rows=gcd_rows, candidate_dispositions=dispositions,
                          distinct_factor_primes=len(support), largest_factor_prime=max(support))
    return classification, all_gcds, measured_orders


def memory_bound(t):
    return 1 + 2 * (t - 2) + 4 * ((t - 2) // 3)


def radial_hits(N, t, coordinate):
    m = (N - 9) // 4
    S = memory_bound(t)
    if m < 9 * S + 24:
        return []
    left = Fraction(7 * m + S - 6, 16)
    right = Fraction(23 * m - S - 12, 32)
    hits = []
    for sign in (1, -1):
        oriented = sign * coordinate % N
        for name, shift in (('C', 2), ('A', 2 * m + 6)):
            r = oriented - shift
            if ceil(left) <= r <= floor(right):
                margins = [128 * (r - left), 128 * (right - r)]
                if sign == -1:
                    name = '-' + name
                    margins.reverse()
                assert all(x.denominator == 1 and x >= 0 for x in margins)
                hits.append({'interval': name, 'margins': [int(x) for x in margins],
                             'r': r, 'integer_radial_interval': [ceil(left), floor(right)]})
    return hits


def reconstruct_certificates(accepted):
    certificates, radial_controls = [], []
    for row in accepted:
        N, L = row['N'], row['L']
        w = N - 3
        first = None
        for t in range(2, L // 2 - 7, 2):
            hits = radial_hits(N, t, w)
            if hits:
                assert len(hits) == 1
                first = t, w, hits[0]
                break
            if (N - 9) // 4 < 9 * memory_bound(t) + 24:
                break
            w = 4 * w % N
        if first is None:
            assert N == 1781
            continue
        t, w, hit = first
        S = memory_bound(t)
        certificate = dict(N=N, L=L, t=t, S=S, w=w,
                           method='four_column_all_history_interval', interval=hit['interval'],
                           endpoint_margins_times_128=hit['margins'], local_size_margin=N-36*S-105,
                           usable_start_margin=L//2-8-t, extinction_by=t+4, J_minus_1=L//2-3)
        assert certificate['extinction_by'] <= certificate['J_minus_1']
        certificates.append(certificate)
        radial_controls.append(dict(N=N, t=t, **hit))
    root, centered = reconstruct_root_certificate()
    return sorted([root] + certificates, key=lambda row: row['N']), radial_controls, centered


def reconstruct_root_certificate():
    N, L = 1781, 204
    m = (N - 9) // 4
    # Walk each relative phase, including odd phases, to identify the unique root.
    positive_root = 5 * pow(2, -1, N) % N
    coordinate = -3 * pow(4, -1, N) % N
    roots = []
    for t in range(L // 2):
        if coordinate in (positive_root, -positive_root % N):
            roots.append((t, coordinate, 1 if coordinate == positive_root else -1))
        coordinate = -2 * coordinate % N
    assert roots == [(90, 888, -1)]
    t, coordinate, sign = roots[0]
    assert 7 <= t <= L // 2 - 4 and t % 2 == 0
    residue_rows = []
    for rho in (m-2, m-1, m, m+1, 2*m+1):
        candidates = [(height, (2*rho-2-height*m) % (4*m))
                      for height in (1, 3) if (2*rho-2-height*m) % 4 == 3]
        assert len(candidates) == 1
        height, residue = candidates[0]
        residue_rows.append(dict(rho=rho, height_modulo_four=height,
                                 residue_modulo_4m=residue, distance_to_zero=min(residue,4*m-residue)))
    residues = sorted({row['residue_modulo_4m'] for row in residue_rows})
    assert residues == sorted((m-4, m, 3*m-6, 3*m-2))
    barrier = min(row['distance_to_zero'] for row in residue_rows)
    assert barrier == m-4 == 439
    S = memory_bound(t)
    assert S == 293 < barrier
    n, odd_digits = (t - 2) // 2, 0
    quotient = 3 * 4 ** n // N
    remaining = quotient
    while remaining:
        odd_digits += remaining % 2
        remaining //= 4
    formal = 4*n-8*odd_digits-sign
    center, kappa = sign*formal, (t-2)//3
    assert formal == 9 and center == -9 and kappa == 29
    corrections = [((v-center)//4) % m for v in residues]
    assert all((v-center) % 4 == 0 for v in residues)
    distance = min(min(a,m-a) for a in corrections)
    assert distance == 109 > kappa
    certificate = dict(N=N, L=L, t=t, S=S, w=coordinate, signed_root='complemented',
                       method='centered_even_root_barrier', required_survivor_memory=barrier,
                       strict_memory_margin=barrier-S, extinction_by=t+1, J_minus_1=L//2-3)
    extra = dict(unique_signed_root=roots, residue_rows=residue_rows,
                 formal_memory=formal, oriented_center=center, correction_budget=kappa,
                 correction_residues=corrections, nearest_correction_distance=distance,
                 centered_margin=distance-kappa, minimum_absolute_survivor_memory=barrier)
    return certificate, extra


def exclusions(failures):
    nonunit = [{'N': N, 'gcd_with_30': gcd(N, 30)} for N in failures if gcd(N, 30) > 1]
    assert len(failures) == 17 and len(nonunit) == 16
    assert [N for N in failures if gcd(N, 30) == 1] == [617093]
    N = 617093
    factors = factor_completely(N)
    assert factors == {'43': 1, '113': 1, '127': 1}
    global_cycle = direct_cycle(N, 28)
    local43 = direct_cycle(43, 7)
    local113 = direct_cycle(113, 28)
    assert len(global_cycle) == 28 and global_cycle[16384] == 14
    assert N-1 not in global_cycle and 42 not in local43
    ratio = 3 * pow(5, -1, 113) % 113
    assert ratio == 91 and ratio not in local113 and pow(ratio, 28, 113) == 112
    return dict(failed_moduli=failures, nonunit_exclusions=nonunit,
                sole_unit_failure=dict(N=N, factors=factors, exact_global_order=len(global_cycle),
                    order_quotient_residues={str(q): next(v for v, e in global_cycle.items() if e == 28//q)
                                             for q in (2, 7)},
                    half_order_residue=16384, odd_local_order=dict(prime=43, order=len(local43)),
                    root_nonmembership=dict(prime=113, ratio=ratio, power=28, residue=112)),
                all_failures_nonqualifying=True,
                finite_cover_exhaustiveness_established_by_this_script=False)


def main():
    preserve_baseline()
    author = json.loads((ROOT / AUTHOR).read_text())
    for path, expected in author['source_sha256'].items():
        assert digest(path) == expected, path
    classification, all_gcds, measured_orders = reconstruct_classification()
    assert classification == author['classification']
    certificates, radial, centered = reconstruct_certificates(classification['accepted'])
    assert certificates == author['extinction_certificates']
    cover = json.loads((ROOT / COVER).read_text())
    for path, expected in cover['source_sha256'].items():
        assert digest(path) == expected, path
    failures = [row['N'] for row in cover['all_failed_moduli_excluded']]
    failure_checks = exclusions(failures)
    assert failure_checks == author['finite_cover_failure_exclusions']
    assert digest(ODD) == 'db141284d9fabfe3a565745352537cd5d25f8c4adb3a89976d2ad718b0e69eb0'
    odd = json.loads((ROOT / ODD).read_text())
    odd_moduli = [row['N'] for row in odd['classification']['accepted']]
    even_moduli = [row['N'] for row in classification['accepted']]
    assert len(odd_moduli) == 9 and len(even_moduli) == 27 and not set(odd_moduli) & set(even_moduli)
    combined = sorted(odd_moduli + even_moduli)
    small = [N for N in combined if N < 24037]
    assert len(combined) == 36 and len(small) == 21 and min(combined) == 1781
    assert combined == author['combined_bounded_order_moduli']
    assert small == author['complete_moduli_below_24037']
    assert 3*8012 == 24036 and max(L for L in range(4, 8012, 8)) == 8004
    assert min(L for L in range(4, 8020, 8) if L > 8004) == 8012
    assert 3998+4 == 8012//2-4 < 8012//2-3
    assert author['local_f4_requires_root_parity'] is False
    sources = (NOTE, SCRIPT, BASELINE, AUTHOR,
        'docs/odd-pulse-finite-arithmetic-even-orders.md',
        'scripts/validate_odd_pulse_finite_arithmetic_even_orders.py', ODD, COVER,
        'docs/odd-pulse-finite-cover-review.md', 'docs/odd-pulse-finite-cover-scan.md',
        'docs/odd-pulse-short-memory-fatal-words.md',
        'docs/odd-pulse-short-memory-fatal-words-review.md',
        'docs/odd-pulse-critical-root-cocycle.md', 'docs/odd-pulse-centered-root-criterion.md',
        'docs/odd-pulse-local-phase-arithmetic.md', 'docs/odd-prime-power-families.md',
        'docs/odd-pulse-residual-arithmetic.md', 'docs/odd-pulse-residual-arithmetic-review.md',
        'docs/odd-pulse-adaptive-memory-half-character.md',
        'docs/odd-pulse-budget-memory-review-half.md')
    report = dict(status='independent_even_order_arithmetic_and_either_parity_closure_review_passed',
        blocking_findings=[], counts=classification['counts'],
        complete_author_classification_matches=True,
        all_gcd_recurrence_results=all_gcds, independently_measured_candidate_orders=measured_orders,
        accepted=classification['accepted'], distinct_factor_primes=classification['distinct_factor_primes'],
        largest_factor_prime=classification['largest_factor_prime'], sieve_bound=250000,
        all_factorizations_reduced_to_one=True, extinction_certificates=certificates,
        independently_derived_radial_windows=radial, centered_root_reconstruction=centered,
        finite_cover_failure_exclusions=failure_checks, combined_bounded_order_moduli=combined,
        complete_moduli_below_24037=small, local_f4_root_parity_requirement=False,
        qualifying_either_parity_first_pulse_class_closed_by_reviewed_composition=True,
        inherited_necessary_auxiliary_L_pair_prefix_scope_retained=True,
        all_width_entry_asserted_by_this_review=False, ordinary_lychrel_existence_asserted=False,
        historical_test_suites_or_raw_replays_run=False, proof_assistant_formalization_asserted=False,
        baseline_sha256=BASELINE_SHA, preserved_non_overview_direct_bindings=2216,
        preserved_unique_non_overview_paths=2201, source_sha256={p: digest(p) for p in sources})
    preserve_baseline()
    (ROOT / REPORT).write_text(json.dumps(report, indent=2, sort_keys=True)+'\n', encoding='utf-8')
    print(json.dumps(dict(status=report['status'], **classification['counts'],
                          four_column_certificates=len(radial), centered_root_certificates=1,
                          excluded_failures=len(failures), combined_moduli=len(combined), small_moduli=len(small))))


if __name__ == '__main__':
    main()
