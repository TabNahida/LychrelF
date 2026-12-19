#!/usr/bin/env python3
"""Exact same-orbit order, terminal-phase, and endpoint-margin controls."""

import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from math import factorial, gcd, isqrt, lcm
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_scalar_pulse_checkpoint import check_text
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/short_orbit_pulse_checkpoint_verification.json'
BASELINE_SHA = 'f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e'
PROOF = 'docs/odd-pulse-same-orbit-arithmetic-bounds.md'
SCRIPT = 'scripts/odd-pulse-same-orbit-arithmetic-controls.py'
REPORT = 'results/odd-pulse-same-orbit-arithmetic-controls.json'
CORE = [(F(a, 512), F(b, 512)) for a, b in
        ((57, 91), (165, 199), (313, 347), (421, 455))]


def digest(name):
    return sha256((ROOT / name).read_bytes()).hexdigest()


def prime_divisors(value):
    factors = []
    p = 2
    while p * p <= value:
        if value % p == 0:
            factors.append(p)
            while value % p == 0:
                value //= p
        p += 1
    if value > 1:
        factors.append(value)
    return factors


def exact_order(modulus, order):
    assert pow(-2, order, modulus) == 1
    factors = prime_divisors(order)
    controls = [pow(-2, order // p, modulus) for p in factors]
    assert all(value != 1 for value in controls)
    return {'modulus': str(modulus), 'order': str(order),
            'prime_divisors_of_order': factors,
            'proper_order_residues': [str(value) for value in controls]}


def orders():
    data = [(3, 1, 1), (7, 6, 1), (13, 12, 1),
            (1093, 364, 2), (6661, 2220, 1),
            (8389, 2796, 1), (11701, 2340, 1)]
    local = {}
    controls = []
    for p, d, w in data:
        assert all(p % q for q in range(2, isqrt(p) + 1))
        assert pow(2, p - 1, p**w) == 1
        assert pow(2, p - 1, p**(w + 1)) != 1
        local[p] = (d, w)
        for e in (1, w, 2 * w, 2 * w + 1):
            controls.append(exact_order(p**e, d * p**max(e - w, 0)))
    mixed = []
    for support in ({3: 2, 7: 2}, {13: 2, 1093: 4},
                    {6661: 2, 8389: 3}, {8389: 2, 11701: 3}):
        N = W = 1
        D = direct_lcm = 1
        for p, e in support.items():
            d, w = local[p]
            N *= p**e
            W *= p**min(e, w)
            D = lcm(D, d)
            direct_lcm = lcm(direct_lcm, d * p**max(e - w, 0))
        M = N // W
        L = D * M // gcd(D, M)
        assert L == direct_lcm == lcm(D, M)
        exact_order(N, L)
        mixed.append({'support': support, 'N': str(N), 'W': str(W),
                      'D': str(D), 'M': str(M), 'L': str(L),
                      'absorption_factor': gcd(D, M),
                      'qualifying_pulse_asserted': False})
    assert mixed[0]['L'] == '42' and mixed[0]['absorption_factor'] == 3
    assert mixed[2]['absorption_factor'] == mixed[3]['absorption_factor'] == 1
    assert sum(F(3**k, factorial(k)) for k in range(9)) > 20
    return controls, mixed


def terminal_classes():
    rows = []
    for residue in range(5, 256, 16):
        a64 = -3 * pow(residue, -1, 64) % 64
        a256 = -3 * pow(residue, -1, 256) % 256
        hit4 = any(lo <= F(a64, 64) <= hi for lo, hi in CORE)
        hit6 = any(lo <= F(a256, 256) <= hi for lo, hi in CORE)
        assert hit4 == (residue % 32 == 21)
        assert hit6 == (residue in (53, 69, 181, 197))
        # At N>=7 the largest correction occurs at the lower N bound.
        for q, a, hit in ((64, a64, hit4), (256, a256, hit6)):
            lower, upper = F(a, q), F(a, q) + F(3, 7*q)
            if hit:
                assert any(lo <= lower <= upper <= hi for lo, hi in CORE)
            else:
                assert all(upper < lo or hi < lower for lo, hi in CORE)
        rows.append({'N_mod_256': residue, 'a64': a64, 'a256': a256,
                     'P_minus_4_core_hit': hit4, 'P_minus_6_core_hit': hit6})
    assert [r['N_mod_256'] for r in rows
            if r['P_minus_4_core_hit'] and r['P_minus_6_core_hit']] == [53, 181]
    N = 11701
    assert all(N % q for q in range(2, isqrt(N) + 1))
    cert = exact_order(N, 2340)
    assert N % 16 == 5 and gcd(N, 15) == 1
    assert pow(-2, 1170, N) == N - 1
    assert pow(-2, 1606, N) == 3 * pow(5, -1, N) % N
    assert pow(5, 2340, N) != 1
    assert -3 * pow(N, -1, 64) % 64 == -3 * pow(N, -1, 256) % 256 == 41
    cert.update({'ratio_exponent': 1606, 'five_to_L': pow(5, 2340, N),
                 'both_terminal_phases_in_core': True})
    return rows, cert


def margins():
    # Coefficients are the lower/upper numerators at denominator 64.
    # Each pair is (coefficient of N, coefficient of S, constant).
    triples = [((7, 4, 41), (11, -4, -3)),
               ((21, 4, 35), (25, -4, -9)),
               ((39, 4, 9), (43, -4, -35)),
               ((53, 4, 3), (57, -4, -41))]
    expected = [(13, 161, 3, 15), (5, 137, 11, 39),
                (13, 33, 3, 143), (5, 9, 11, 167)]
    rows = []
    for a, (lo, hi), target in zip((41, 89, 169, 217), triples, expected):
        result = (a - 4*lo[0], 4*lo[2] - 3,
                  4*hi[0] - a, 3 - 4*hi[2])
        assert result == target and 4*lo[1] == -4*hi[1] == 16
        # Under 3N>=16S+143, each remaining margin is nonnegative for N>=3.
        for coefficient, constant in ((result[0], result[1]), (result[2], result[3])):
            assert (coefficient - 3)*3 + 143 - constant >= 0
        rows.append({'a256': a, 'lower_N_coefficient': result[0],
                     'lower_constant': result[1], 'upper_N_coefficient': result[2],
                     'upper_constant': result[3], 'memory_coefficient': 16})
    # The four-column core inclusion margins have denominator 512.
    four = [((14, 8, 82), (23, -4, 1)),
            ((41, 4, 63), (50, -8, -18)),
            ((78, 8, 18), (87, -4, -63)),
            ((105, 4, -1), (114, -8, -82))]
    inclusion = []
    for (lo, hi), (core_lo, core_hi) in zip(four, CORE):
        assert 512*core_lo - 4*lo[0] == 1
        assert 4*hi[0] - 512*core_hi == 1
        inclusion.extend([(4*lo[1], 4*lo[2]), (-4*hi[1], -4*hi[2])])
    assert inclusion == [(32, 328), (16, -4), (16, 252), (32, 72),
                         (32, 72), (16, 252), (16, -4), (32, 328)]
    # All use S<5L/3. The larger short-orbit hypothesis suffices.
    assert F(32*5, 3) < 60 and F(16*5, 3) < 60
    assert 3*60 > F(16*5, 3) and 3*328 > 143
    assert F(60, 4) == 9*F(5, 3) and F(328 - 9, 4) > 24
    assert F(3, 64*193) < F(1, 4096)
    cutoff_margin = F(964, 1024)*2**44 - 328
    assert cutoff_margin == 16561393893048 > 0
    return rows, {'core_inclusion_requirements': inclusion,
                  'combined_sufficient_short_orbit_bound': 'N>=60L+328',
                  'long_short_split_margin_at_N_2pow44': str(cutoff_margin)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=ROOT / REPORT)
    args = parser.parse_args()
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT / BASELINE).read_text())
    assert preserve(baseline) == 2156
    paths = set(baseline['inherited_non_overview_files_sha256']) | set(baseline['new_files_sha256'])
    assert len(paths) == 2145
    local, mixed = orders()
    residues, example = terminal_classes()
    terminal_margins, inclusion = margins()
    names = (PROOF, SCRIPT, BASELINE, 'docs/odd-pulse-antipodal-cutoff.md',
             'docs/odd-pulse-fixed-support-extinction.md',
             'docs/odd-pulse-short-orbit-symbolic-obstructions.md',
             'docs/odd-pulse-short-memory-fatal-words.md',
             'docs/odd-pulse-robust-interval-union.md')
    check_text(names)
    report = {'status': 'same_orbit_arithmetic_exact_controls_passed',
              'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
              'preserved_direct_bindings': 2156, 'preserved_distinct_paths': 2145,
              'local_order_controls': local, 'mixed_order_controls': mixed,
              'terminal_residue_classes': residues, 'qualifying_11701_control': example,
              'P_minus_6_three_column_margin_controls': terminal_margins,
              'four_column_core_inclusion': inclusion,
              'weighted_squareful_eventual_extinction_proved': True,
              'varying_prime_support_with_bounded_absorption_allowed': True,
              'fixed_cofactor_varying_prime_eventual_extinction_proved': True,
              'P_minus_6_hit_is_usable_under_stated_margin': True,
              'independent_balanced_cover_certificate_verified_in_this_script': False,
              'ordinary_lychrel_existence_asserted': False,
              'broad_scan_performed': False, 'new_raw_tail_replay_performed': False,
              'inherited_suites_rerun': False,
              'source_sha256': {name: digest(name) for name in names}}
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    check_text((str(args.output.relative_to(ROOT)),))
    print(json.dumps({'status': report['status'], 'local_order_controls': len(local),
                      'mixed_order_controls': len(mixed), 'terminal_classes': len(residues),
                      'preserved_direct_bindings': 2156, 'preserved_distinct_paths': 2145}))


if __name__ == '__main__':
    main()
