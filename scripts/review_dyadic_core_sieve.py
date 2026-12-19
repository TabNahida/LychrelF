"""Independent numeric exceptional-state controls and sieve quantifier audit."""

from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BITS = list(product((0, 1), repeat=8))


def value(raw, base):
    a, c, den = raw
    result = Fraction(a*base+c, den)
    assert result.denominator == 1
    return int(result)


def numeric_edge(base, p, t, old, new):
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    pair = p-hl+base*hnl
    high = pair+hnr-base*hr
    numerator = (pair-4*high-2*t + base*(2*(cnl+cr+dnl)+enl+er)
                 -2*(cl+cnr+dl)-el-enr)
    low, remainder = divmod(numerator, 4)
    if remainder:
        return None
    zl = low+high+cl-base*cnl
    zr = low+high+cnr-base*cr
    fl = zl+zr+dl-base*dnl
    fr = zl+zr+dnr-base*dr
    yl = fl+t+el-base*enl
    yr = fl+t+enr-base*er
    digits = (low, high, zl, zr, fl, fr, yl, yr)
    if not all(0 <= digit < base for digit in digits):
        return None
    assert yl+yr+hl-base*hnl == p
    assert yl+yr+hnr-base*hr == high
    even = ((cnl, cnr) == (cr, cl) and (dnl, dnr) == (dr, dl)
            and enl == enr and hnl == hnr and low == high)
    return low, fr, tuple(new), high, even


def singleton(domain):
    return domain['minimum_base'] == domain['maximum_base']


def controls(data):
    singletons = assignments = incoming = odd_count = even_count = 0
    bases = set()
    for graph in data['graphs']:
        assert graph['status'] == 'complete_domain_graph' and graph['cap'] is None
        assert graph['pending_sources'] == []
        rows = graph['states']
        assert len(rows) == graph['state_count'] == graph['expanded_sources']
        for row in rows:
            for edge in row['edges']:
                target = rows[edge['target']]
                if not singleton(target['domain']):
                    continue
                beta = target['domain']['minimum_base']
                dom = row['domain']
                assert beta >= dom['minimum_base'] and (dom['maximum_base'] is None or beta <= dom['maximum_base'])
                assert beta % dom['modulus'] == dom['residue']
                p, t = [value(x, beta) for x in row['state'][:2]]
                expected = numeric_edge(beta, p, t, row['state'][2], target['state'][2])
                actual = (*[value(x, beta) for x in target['state'][:2]], tuple(target['state'][2]),
                          value(edge['high_digit'], beta), edge['even_acceptance'] is not None)
                assert expected == actual
                incoming += 1
            if not singleton(row['domain']):
                continue
            beta = row['domain']['minimum_base']
            bases.add(beta)
            assert row['state'][0][0] == row['state'][1][0] == 0
            p, t = [value(x, beta) for x in row['state'][:2]]
            old = row['state'][2]
            cl, cr, dl, dr, el, er, hl, hr = old
            middle = 2*t+el-beta*er
            odd = cl == cr and dl == dr and 0 <= middle < beta and 2*middle+hl-beta*hr == p
            assert odd == (row['odd_acceptance'] is not None)
            if odd:
                assert singleton(row['odd_acceptance']) and row['odd_acceptance']['minimum_base'] == beta == 26
                odd_count += 1
            expected = [answer for new in BITS if (answer := numeric_edge(beta, p, t, old, new)) is not None]
            actual = []
            for edge in row['edges']:
                target = rows[edge['target']]
                assert singleton(target['domain']) and target['domain']['minimum_base'] == beta
                accepted = edge['even_acceptance']
                if accepted is not None:
                    assert singleton(accepted) and accepted['minimum_base'] == beta == 26
                    even_count += 1
                actual.append((*[value(x, beta) for x in target['state'][:2]], tuple(target['state'][2]),
                               value(edge['high_digit'], beta), accepted is not None))
            assert sorted(expected) == sorted(actual)
            singletons += 1
            assignments += 256
    assert singletons == 227 and assignments == 58112
    return {'singleton_states': singletons, 'numeric_carry_assignments': assignments,
            'edges_entering_singleton_states': incoming, 'exceptional_bases': sorted(bases),
            'odd_acceptances_at_singletons': odd_count, 'even_acceptances_from_singletons': even_count}


def integer_witness():
    base, word = 26, [6, 14, 7]
    initial = current = sum(digit*base**(2-i) for i, digit in enumerate(word))
    def reverse(value, width):
        result = 0
        for _ in range(width):
            value, digit = divmod(value, base)
            result = base*result+digit
        assert value == 0
        return result
    for width in (3, 4):
        middle = current+base*reverse(current, width)+base-1-base**width
        assert 0 <= middle < base**(width+1)
        current = middle+reverse(middle, width+1)+1
        assert 0 <= current < base**(width+1)
    assert current == (base-1)*base**4+base*initial


def main():
    report_path, validation_path = 'results/dyadic_core_sieve.json', 'results/dyadic_core_sieve_validation.json'
    data = json.loads((ROOT/report_path).read_text())
    validation = json.loads((ROOT/validation_path).read_text())
    for artifact in (data, validation):
        for path, expected in artifact['sources_sha256'].items():
            assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    profiles = data['profiles']
    excluded = [r for r in range(256) if any(r % modulus == residue for residue, modulus in profiles)]
    assert all(sum(r % modulus == residue for residue, modulus in profiles) <= 1 for r in range(256))
    assert len(excluded) == 30 and all(r % 4 == 2 for r in excluded)
    remaining = [r for r in range(2, 256, 4) if r not in excluded]
    surviving = [r for r in range(768) if r % 256 in remaining and r % 3 != 1]
    assert len(remaining) == 34 and len(surviving) == 68
    assert Fraction(len(surviving), 768) == Fraction(17, 192)
    integer_witness()
    sources = ['docs/dyadic-core-base-sieve.md', 'scripts/certify_dyadic_core_sieve.py',
               'scripts/validate_dyadic_core_sieve.py', report_path, validation_path,
               'scripts/parametric_core_bases.py', 'scripts/parametric_core_recurrence.py',
               'docs/dyadic-core-base-sieve-review.md', 'scripts/review_dyadic_core_sieve.py']
    result = {'status': 'independent_conceptual_review_and_numeric_exception_controls_passed',
        'conceptual_defects_found': [], 'owner_sources_modified': False,
        'exceptional_state_controls': controls(data),
        'progression_controls': {'disjoint_profiles': len(profiles), 'excluded_mod256_classes': len(excluded),
            'remaining_mod256_classes': len(remaining), 'surviving_mod768_classes': surviving,
            'upper_density': '17/192', 'positive_exception': 26},
        'quantifier_review': {'all_width_closure_supported': True, 'all_base_progressions_supported': True,
            'remaining_classes_proved_accepting': False, 'density_existence_or_attainment_claimed': False},
        'sources_and_artifacts_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
        'scope': 'Conceptual review and numeric exceptional-branch controls; the full symbolic graph validator is not rerun or replaced.'}
    (ROOT/'results/dyadic_core_sieve_review.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('status', 'exceptional_state_controls', 'quantifier_review')}))


if __name__ == '__main__':
    main()
