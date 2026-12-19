"""Independently check the fourth-entry gate using residual-sum coordinates."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import raw_columns

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
NOTE = 'docs/odd-valuation-three-fourth-entry-center-filter-review.md'
SCRIPT = 'scripts/review_odd_valuation_three_fourth_entry_center_filter.py'
REPORT = 'results/odd_valuation_three_fourth_entry_center_filter_review.json'
AUTHOR_NOTE = 'docs/odd-valuation-three-fourth-entry-center-filter.md'
AUTHOR_SCRIPT = 'scripts/verify_odd_valuation_three_fourth_entry_center_filter.py'
AUTHOR_REPORT = 'results/odd_valuation_three_fourth_entry_center_filter.json'


def digest(name):
    return sha256((ROOT / name).read_bytes()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    assert preserve(json.loads((ROOT / BASELINE).read_text())) == 2300


def add(*expressions):
    return tuple(sum(values) for values in zip(*expressions))


def scale(value, factor):
    return tuple(factor * entry for entry in value)


def infeasible(rows):
    """Exact Fourier-Motzkin elimination over rational h,k, not sampled bases."""
    rows = [tuple(map(Fraction, row)) for row in rows]
    while len(rows[0]) > 1:
        positive = [row for row in rows if row[0] > 0]
        negative = [row for row in rows if row[0] < 0]
        following = [row[1:] for row in rows if row[0] == 0]
        for pos in positive:
            for neg in negative:
                following.append(tuple(-neg[0] * x + pos[0] * y
                                       for x, y in zip(pos[1:], neg[1:])))
        rows = following or [(Fraction(0),) * (len(rows[0]) - 1)]
    return any(row[0] < 0 for row in rows)


def prove_nonnegative(expression, domain):
    # An integer affine expression is negative exactly when it is at most -1.
    violation = add(scale(expression, -1), (0, 0, -1))
    assert infeasible(domain + [violation]), (expression, domain)


def symbolic_residual_coordinates():
    # m=2h+1, b=4h+3, T=4k+c. This includes all odd m>=3.
    base, top = (4, 0, 3), (4, 0, 2)
    cases, checked = [], 0
    for c, a, e, final in product((1, 3), (0, 1), (0, 1), (0, 1)):
        f = int(c == 1)
        domain = [(1, 0, -1), (0, 1, -int(c == 1 and e == 0)),
                  (1, -1, -int(c == 3))]
        domain += [(2, -4, -c)] if final == 0 else [(-2, 4, c-1)]
        assert not infeasible(domain)
        T = (0, 4, c)
        u = (2, 2, 1) if f else (0, 2, 1)
        z = scale(add(u, (0, 0, -1)), Fraction(1, 2)) if a else scale(add(u, base), Fraction(1, 2))
        low = add(scale(u, 2), (0, 0, e), scale(base, -f))
        pending = (0, 0, 1-e+f)
        qlow = add(scale(T, 2), (0, 0, 1), scale(base, -final))
        qhigh = add(scale(T, 2), (0, 0, final), scale(base, -final))
        assert add(scale(z, 2), (0, 0, a), scale(base, -(1-a))) == u
        assert add(low, pending) == T
        assert all(Fraction(value).denominator == 1 for expression in
                   (z, u, low, pending, T, qlow, qhigh) for value in expression)
        for expression in (z, u, low, pending, T, qlow, qhigh):
            prove_nonnegative(expression, domain)
            prove_nonnegative(add(top, scale(expression, -1)), domain)
            checked += 2
        cases.append(dict(T_modulo_four=c, a=a, e=e, f=f, final_carry=final,
                          domain_nonnegative=domain, z=list(map(int, z)), u=u,
                          P1_low=low, P1_pending=pending, T=T,
                          residual_low=qlow, residual_high=qhigh))
    return dict(parameterization='m=2h+1, T=4k+c, h>=1; c in {1,3}',
                cases=cases, exact_integer_digit_inequalities=checked)


def literal_pair_of_closures(m, a, e, f, z):
    base = 2*m+1
    outgoing, u = divmod(2*z+a, base)
    if outgoing != 1-a:
        return None
    outgoing, v = divmod(2*u+e, base)
    if outgoing != f:
        return None
    p = 1-e+f
    source = v+base*p
    first = source + p+base*v
    if first >= base**2:
        return None
    reverse_first = (first % base)*base + first//base
    result = first+reverse_first+1
    return u, v+p, [v, p], [result % base, (result//base) % base, result//base**2]


def formula(m, a, e, f, z):
    base = 2*m+1
    u = 2*z+a-base*(1-a)
    if u % 2 != 1 or not 1 <= u <= 2*m-1 or f != int(u >= m) or (u == m and e == 0):
        return None
    T = 2*u+1-2*m*f
    digits = [2*T+1, 2*T, 0] if T < m else [2*(T-m), 2*(T-m), 1]
    return u, T, [2*u+e-base*f, 1-e+f], digits


def finite_controls():
    result = []
    for m in (3, 7, 9, 17, 33, 1753):
        accepted = Counter()
        for a, e, f in product((0, 1), repeat=3):
            for z in range(2*m+1):
                literal = literal_pair_of_closures(m, a, e, f, z)
                assert literal == formula(m, a, e, f, z)
                if literal:
                    accepted[literal[1]] += 1
        assert accepted == Counter({T: 2 if T == 1 else 4 for T in range(1, 2*m, 2)})
        result.append(dict(m=m, choices=8*(2*m+1), accepted=sum(accepted.values()),
                           residual_count=len(accepted)))
    assert formula(9, 1, 0, 1, 4) is None
    assert literal_pair_of_closures(9, 1, 0, 1, 4) is None
    assert formula(9, 1, 1, 1, 4)[1] == 1
    return result


def reflection_controls():
    checks = 0
    for base in (7, 19):
        for a, d, e, f in product((0, 1), repeat=4):
            for z in range(base):
                u, v = 2*z+a-base*d, 4*z+2*a-2*base*d+e-base*f
                actual = 0 <= u < base and 0 <= v < base
                # For a reflected target, the raw equations force these digits.
                x, A, D, E, F = 2*z, d, a, f, e
                raw_u, raw_v = x+a-base*A, x+D-base*d
                low = raw_u+raw_v+e-base*E
                following = raw_u+raw_v+F-base*f
                reflected = all(0 <= q < base for q in (raw_u, raw_v, low, following))
                assert actual == reflected
                assert (raw_u, raw_v, low, following) == (u, u, v, v)
                checks += 1
    return dict(complete_bit_digit_cases=checks, final_pending_equals_actual_low=True)


def frozen_columns():
    certificate = 'results/odd_higher_valuation_short_entry_certificate.json.gz'
    validation = 'results/odd_higher_valuation_short_entry_validation.json'
    validated = json.loads((ROOT/validation).read_text())
    assert validated['certificate_sha256'] == digest(certificate)
    assert validated['status'] == 'odd_higher_valuation_short_entry_independently_verified'
    saved = json.loads(gzip.decompress((ROOT/certificate).read_bytes()))
    digits = saved['literal_witness']['literal_digits']
    triples = [((1,1,1,0,1751),(1,0,0,0,1),3507,1753),
               ((1,0,0,1,2637),(0,0,1,1,871),2188,3507),
               ((1,0,0,0,1362),(0,1,0,0,826),412,2188)]
    for time, (before, after, x, y) in zip((2,1,0), triples):
        bstate = before[:4] + ((0,before[4]),)
        candidates = list(raw_columns((0,3507), bstate, (0,y), (0,0)))
        expected = ((0,x), after[:4] + ((0,after[4]),), (0,0))
        assert expected in candidates
        source, target = digits[time], digits[time+1]
        assert source[695]+source[len(source)-696] == x
        assert target[695]+target[len(target)-696] == y
        assert target[len(target)-696] == before[4]
        bad = (after[0]^1,) + after[1:]
        assert ((0,x), bad[:4] + ((0,bad[4]),), (0,0)) not in candidates
    assert digits[0][695] == 206
    actual = literal_pair_of_closures(1753,1,0,0,871)
    assert actual == (1743,3487,[3486,1],[3468,3468,1])
    assert digits[-1][696:-696] == actual[3]
    return dict(last_raw_columns=triples, source_middle_digit=206,
                residual=actual[3], full_prefix_and_literal_replay_imported=True,
                new_full_prefix_or_literal_replay=False)


def main():
    preservation()
    authored = json.loads((ROOT/AUTHOR_REPORT).read_text())
    assert authored['status'] == 'valuation_three_fourth_entry_center_gate_and_residual_family_verified'
    for name, expected in authored['source_sha256'].items():
        assert digest(name) == expected, name
    symbolic = symbolic_residual_coordinates()
    finite = finite_controls()
    reflection = reflection_controls()
    witness = frozen_columns()
    names = (BASELINE, NOTE, SCRIPT, AUTHOR_NOTE, AUTHOR_SCRIPT, AUTHOR_REPORT,
             'docs/odd-stationary-preimages.md', 'docs/odd-interval-centers.md',
             'docs/odd-finite-entry.md', 'docs/odd-valuation-three-four-row-cutoff-review.md',
             'results/odd_higher_valuation_short_entry_certificate.json.gz',
             'results/odd_higher_valuation_short_entry_validation.json',
             'scripts/validate_binary_guarded_returns.py',
             'scripts/validate_odd_single_critical_depth.py')
    result = dict(status='fourth_entry_center_filter_independently_reviewed',
                  baseline_sha256=BASELINE_SHA, preserved_direct_bindings=2300,
                  symbolic_residual_coordinates=symbolic, finite_controls=finite,
                  reflection_controls=reflection, frozen_witness_control=witness,
                  terminal_gate_and_language_equivalence_mathematically_reviewed=True,
                  local_arithmetic_scope='all odd m>=3',
                  temporal_scope='only where the three stated prefix exclusions hold',
                  base_224691_fourth_predecessor_extinction_assumed=False,
                  arbitrary_local_tuple_root_reachability_asserted=False,
                  universal_odd_base_termination_asserted=False,
                  historical_producer_or_test_suite_rerun=False,
                  source_sha256={name:digest(name) for name in names})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status=result['status'],symbolic_cases=len(symbolic['cases']),
                          exact_digit_inequalities=symbolic['exact_integer_digit_inequalities'],
                          literal_choices=sum(row['choices'] for row in finite))))


if __name__ == '__main__':
    main()
