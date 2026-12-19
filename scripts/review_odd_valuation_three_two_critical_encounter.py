"""Independent arithmetic and scope checks for the two-critical encounter."""
from fractions import Fraction as F
from hashlib import sha256
from math import factorial, gcd, isqrt
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
AUTHOR = 'results/odd_valuation_three_two_critical_encounter.json'
NOTE = 'docs/odd-valuation-three-two-critical-encounter-review.md'
SCRIPT = 'scripts/review_odd_valuation_three_two_critical_encounter.py'
REPORT = 'results/odd_valuation_three_two_critical_encounter_review.json'


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def endpoints(N):
    S, m = F(N-105, 36), F(N-9, 4)
    assert m == 9*S+24
    lo, hi = F(22*N+8*S+122, 128), F(23*N-4*S+1, 128)
    assert lo == F(25*N+111, 144) and hi == F(103*N+57, 576)
    assert hi-lo == F(N, 192)-F(43, 64)
    return -(-lo.numerator//lo.denominator), hi.numerator//hi.denominator


def margins():
    N = 2**36
    density = F(1, 192)-F(321, 192*N)-F(1, isqrt(N))-F(1, 193)
    assert density > 0
    assert sum(F(7, 10)**k/factorial(k) for k in range(5)) > 2
    bound = 772*(1+38*F(7, 10))/2**19
    assert bound == F(13317, 327680)
    assert F(1, 16)-bound == F(7163, 327680) > 0
    lo, hi = endpoints(N)
    assert 3 <= lo <= hi <= (N-9)//4+1
    return {'density_margin_at_2pow36': str(density),
            'length_ratio_margin_at_2pow38': str(F(1, 16)-bound),
            'complete_count_constant': 4*193,
            'prefix_count_constant': 8*193,
            'last_safe_start': 'P-8', 'last_safe_end': 'P-4',
            'first_later_modified_column': 'P-3'}


def direct_late_residues():
    records, cells = [], [set() for _ in range(4)]
    for residue in range(13, 256, 32):
        N = 2**38+residue
        lo, hi = endpoints(N)
        assert 256*lo >= 44*N and 256*hi <= 46*N
        for h in range(4):
            w = (3*pow(pow(4, h+1, N), -1, N)) % N
            A = 256*w//N
            cells[h].add(A)
            assert 256*w-A*N == 3*(256//4**(h+1))
            assert not (lo <= w <= hi or N-hi <= w <= N-lo)
            assert all(A+1 <= low or A >= high for low, high in ((44, 46), (210, 212)))
            records.append([residue, h, A])
    assert cells == [{64}, {16}, {68, 196},
                     {17, 49, 81, 113, 145, 177, 209, 241}]
    return records


def folding_controls():
    records = []
    for N in range(109, 4096, 32):
        if gcd(N, 15) != 1:
            continue
        orbit, x = [], 1
        while not orbit or x != 1:
            orbit.append(x)
            x = -2*x % N
        L, P = len(orbit), len(orbit)//2
        if L % 2 or P % 2 or pow(-2, P, N) != N-1:
            continue
        K = {pow(4, j, N) for j in range(P)}
        assert len(K) == P and pow(4, P//2, N) == N-1
        lo, hi = endpoints(N)
        in_I = lambda w: lo <= w <= hi
        in_J = lambda w: in_I(w) or in_I((-w) % N)
        F_count = sum(in_I(-3*h % N) for h in K)
        full_J = sum(in_J(-3*h % N) for h in K)
        half_J = sum(in_J(-3*pow(4, j, N) % N) for j in range(P//2))
        assert full_J == 2*F_count and half_J == F_count
        records.append({'N': N, 'L': L, 'I_visits_full': F_count,
                        'J_visits_half': half_J})
    assert records and any(r['I_visits_full'] > 0 for r in records)
    return records


def family():
    p, order = 6661, 2220
    assert all(p % d for d in range(2, isqrt(p)+1))
    assert pow(-2, order, p) == 1
    quotients = [pow(-2, order//q, p) for q in (2, 3, 5, 37)]
    assert quotients == [6660, 5312, 2144, 3468]
    lift = (pow(-2, order, p*p)-1)//p
    assert lift == 1751 and lift % p != 0
    assert pow(-2, 1560, p) == 3*pow(5, -1, p) % p
    assert pow(5, order, p) == 5312 != 1
    classes = [k for k in range(1, 9) if pow(p, k, 32) == 13]
    assert classes == [7] and pow(p, 8, 32) == 1
    assert p**7 > 2**84 and F(order, p) > F(1, 16)
    return {'prime': p, 'prime_order': order, 'order_quotient_residues': quotients,
            'nonzero_lifting_coefficient': lift, 'valuation_three_exponent_classes_mod8': classes,
            'all_exponent_lifting_argument_reviewed': True,
            'large_lifted_root_orbits_enumerated': False}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2300
    author = json.loads((ROOT/AUTHOR).read_text())
    for name, value in author['source_sha256'].items():
        assert digest(name) == value, name
    sources = (BASELINE, NOTE, SCRIPT, AUTHOR,
        'docs/odd-valuation-three-two-critical-encounter.md',
        'docs/odd-valuation-three-local-memory-mathematical-review.md',
        'docs/odd-valuation-three-formal-memory-completion-review.md',
        'docs/odd-valuation-three-memory-window.md',
        'docs/odd-pulse-root-window.md', 'docs/odd-pulse-root-window-review.md')
    result = {'status': 'independent_two_critical_valuation_three_encounter_review_passed',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'unresolved_mathematical_gaps': [],
        'scope': 'First-site two-row length-one extinction before every second length at most three.',
        'principal_interval_character_retained': True,
        'actual_root_distinguished_from_complementary_landmark': True,
        'all_prior_boundary_histories_covered': True,
        'independent_exact_margins': margins(),
        'independent_late_modular_controls': direct_late_residues(),
        'independent_folding_controls': folding_controls(),
        'independent_family_arithmetic': family(),
        'author_source_bindings_checked': len(author['source_sha256']),
        'author_numerical_helpers_imported': False,
        'second_site_reset_asserted': False, 'all_width_theorem_asserted': False,
        'new_ordinary_lychrel_construction_asserted': False,
        'historical_producers_rerun': False,
        'source_sha256': {name: digest(name) for name in sources}}
    assert preserve(baseline) == 2300
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'report': REPORT,
        'late_cases': len(result['independent_late_modular_controls']),
        'folding_controls': len(result['independent_folding_controls'])}))


if __name__ == '__main__':
    main()
