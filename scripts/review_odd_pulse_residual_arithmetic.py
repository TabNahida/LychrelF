"""Independently check all signed-gcd candidates and finite fatal windows.

Use the author's saved prime factorizations as certificates, verifying
primality and completeness. Do not import the authored classifier.
"""
from hashlib import sha256
from math import gcd, isqrt, prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
AUTHOR = 'results/odd-pulse-residual-arithmetic-controls.json'
NOTE = 'docs/odd-pulse-residual-arithmetic-review.md'
SCRIPT = 'scripts/review_odd_pulse_residual_arithmetic.py'
REPORT = 'results/odd_pulse_residual_arithmetic_independent_review.json'


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def divisors(factors):
    result = {1}
    for p, e in sorted(factors.items()):
        old = set(result)
        value = 1
        for _ in range(e):
            value *= p
            result |= {d*value for d in old}
    return sorted(result)


def orbit(N, bound):
    rows, value = [], 1
    while not rows or value != 1:
        assert len(rows) < bound
        rows.append(value)
        value = (N-2)*value % N
    assert len(rows) == len(set(rows))
    return rows


def check_classification(data):
    saved = {(r['h'], r['sign']): r for r in data['gcd_rows']}
    assert len(saved) == len(data['gcd_rows']) == 527
    prime_set = set()
    candidate_rows, accepted = [], []
    counts = dict(gcd_pairs=0, nontrivial=0, divisors=0, congruence=0,
                  exact_order=0, odd_root=0, positive=0)
    # Iterate three integer powers by their h -> h+2 recurrences.
    a, b, c = 4, 3, 5
    for h in range(1, 2002, 2):
        for sign in (1, -1):
            value = gcd(a+1, b-sign*c)
            counts['gcd_pairs'] += 1
            if value == 1:
                assert (h, sign) not in saved
                continue
            record = saved[h, sign]
            assert value == record['gcd']
            factors = {int(p): e for p, e in record['factors'].items()}
            assert all(prime(p) and type(e) is int and e >= 1 for p, e in factors.items())
            assert prod(p**e for p, e in factors.items()) == value
            prime_set.update(factors)
            counts['nontrivial'] += 1
            for N in divisors(factors):
                counts['divisors'] += 1
                if N <= 9 or N % 16 != 5:
                    continue
                counts['congruence'] += 1
                sequence = orbit(N, 4*h)
                row = {'N': N, 'h': h, 'sign': sign}
                if len(sequence) != 4*h:
                    row['status'] = 'proper_divisor_order'
                else:
                    counts['exact_order'] += 1
                    ratio = 3*pow(5, -1, N) % N
                    e = sequence.index(ratio) if ratio in sequence else None
                    if e is None or e % 2:
                        row.update(status='not_an_even_root_logarithm', exponent=e)
                    elif 5 in sequence:
                        counts['odd_root'] += 1
                        row.update(status='stationary_positivity_fails', exponent=e,
                                   five_exponent=sequence.index(5))
                    else:
                        counts['odd_root'] += 1
                        counts['positive'] += 1
                        assert sequence[2*h] == N-1 and (-1)**(e//2) == sign
                        row.update(status='accepted', exponent=e)
                        accepted.append((N, len(sequence), e))
                candidate_rows.append(row)
        a, b, c = 16*a, 9*b, 25*c
    assert counts == data['counts']
    assert len(prime_set) == data['distinct_factor_primes'] == 184
    assert max(prime_set) == data['largest_factor_prime'] == 186601
    expected = {(r['N'], r['h'], r['sign']): r for r in data['candidate_dispositions']}
    assert len(expected) == len(candidate_rows) == 335
    for row in candidate_rows:
        original = expected[row['N'], row['h'], row['sign']]
        assert all(original[k] == v for k, v in row.items())
    assert sorted(accepted) == [(r['N'], r['L'], r['exponent']) for r in data['accepted']]
    assert min(L for _, L, _ in accepted) == 1284
    return {'counts': counts, 'prime_certificates_checked': len(prime_set),
            'accepted_moduli': [N for N, _, _ in sorted(accepted)],
            'minimum_qualifying_odd_root_order': 1284}


def window(row):
    N, t, L = row['N'], row['t'], row['L']
    m = (N-9)//4
    S = 1+2*(t-2)+4*((t-2)//3)
    value = N-3
    for _ in range((t-2)//2):
        value = 4*value % N
    assert (S, value) == (row['S'], row['w'])
    assert t % 2 == 0 and 2 <= t <= L//2-8 and m >= 9*S+24
    low = (7*m+S-6+15)//16
    high = (23*m-S-12)//32
    assert low <= high
    hits = [low+shift <= signed <= high+shift
            for shift in (2, 2*m+6) for signed in (value, N-value)]
    assert sum(hits) == 1
    assert row['extinction_by'] == t+4 <= L//2-3
    return {'N': N, 't': t, 'radial_lower': low, 'radial_upper': high}


def check_family(data, negative):
    records = data['local_prime_certificates']
    for record in records:
        p, d, e = record['prime'], record['order'], record['ratio_exponent']
        assert prime(p)
        group = orbit(p, d)
        assert len(group) == d and group[e] == 3*pow(5, -1, p) % p
        lift = (pow(-2, d, p*p)-1)//p
        assert lift == record['lifting_coefficient'] != 0
    assert 5 not in orbit(109, 36)
    assert gcd(36, 2220) == 12 and (28-1588) % 12 == 0
    assert gcd(109*4441, 36*2220) == 1
    assert 36*2220//12 == 6660
    assert all(upper > 2**44 for upper in data['exponent_tail_lower_bounds'].values())
    assert data['exponent_tail_lower_bounds'] == {
        'a_at_least_5_b_positive': 109**5*4441,
        'a_positive_b_at_least_5': 109*4441**5,
        'a_at_least_3_b_at_least_2': 109**3*4441**2}
    for record in data['subcutoff_exceptions']:
        a, b = record['a'], record['b']
        assert (a+2*b) % 4 == 3
        assert record['certificate']['N'] == 109**a*4441**b < 2**44
        window(record['certificate'])
    assert negative['N'] == 61*109*541
    assert 3*pow(5, -1, negative['N']) % negative['N'] not in orbit(negative['N'], 540)
    assert 5 not in orbit(negative['N'], 540)
    for record in negative['local_data']:
        assert orbit(record['prime'], record['order'])[record['ratio_exponent']] == 3*pow(5, -1, record['prime']) % record['prime']
    assert 44 % 12 != 28 % 12
    return {'local_prime_certificates': 2, 'subcutoff_windows': 2,
            'odd_part_CRT_counterexample_checked': True}


def main():
    data = json.loads((ROOT/AUTHOR).read_text())
    for path, expected in data['source_sha256'].items():
        assert digest(path) == expected, path
    classification = check_classification(data['classification'])
    windows = [window(row) for row in data['finite_extinction']]
    family = check_family(data['mixed_prime_family'], data['signed_gcd_insufficiency'])
    sources = list(data['source_sha256']) + [AUTHOR, NOTE, SCRIPT]
    report = {
        'status': 'independent_residual_arithmetic_and_family_review_passed',
        'classification': classification, 'finite_windows': windows, 'family': family,
        'author_source_bindings_checked': len(data['source_sha256']),
        'authored_classifier_imported': False,
        'historical_suites_or_broad_modulus_scan_rerun': False,
        'ordinary_lychrel_existence_asserted': False,
        'source_sha256': {p: digest(p) for p in sources}}
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'signed_gcds': 2002,
                      'candidate_dispositions': 335, 'finite_windows': len(windows)}))


if __name__ == '__main__':
    main()
