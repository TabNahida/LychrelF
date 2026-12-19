"""Exact controls for the failed short-orbit cover and its scope.

Only a four-point limiting coset and five specified family members are
checked. No broad modulus scan or raw pulse simulation is performed.
"""

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/character_pulse_checkpoint_verification.json'
BASELINE_SHA = '967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7'
NOTE = 'docs/odd-pulse-short-orbit-cover-attempt.md'
SCRIPT = 'scripts/odd-pulse-short-orbit-cover-controls.py'
OUTPUT = 'results/odd-pulse-short-orbit-cover-controls.json'
LIMITING_ENDPOINTS = ((113, 175), (337, 399), (625, 687), (849, 911))
LOWER_CORRECTIONS = (647, 551, 135, 39)
UPPER_CORRECTIONS = (-39, -135, -551, -647)


def ceil_fraction(value):
    return -((-value.numerator)//value.denominator)


def floor_fraction(value):
    return value.numerator//value.denominator


def jacobi(numerator, denominator):
    """Evaluate a Jacobi symbol using only Euclidean integer operations."""
    assert denominator > 0 and denominator % 2 == 1
    numerator %= denominator
    sign = 1
    while numerator:
        while numerator % 2 == 0:
            numerator //= 2
            if denominator % 8 in (3, 5):
                sign = -sign
        numerator, denominator = denominator, numerator
        if numerator % 4 == denominator % 4 == 3:
            sign = -sign
        numerator %= denominator
    return sign if denominator == 1 else 0


def finite_intervals(modulus):
    m = (modulus-9)//4
    l = ceil_fraction(Fraction(113*m-96, 256))
    u = floor_fraction(Fraction(175*m-128, 256))
    original = sorted(((l+2, u+2), (l+2*m+6, u+2*m+6),
                       (modulus-u-2, modulus-l-2),
                       (modulus-u-2*m-6, modulus-l-2*m-6)))
    converted = [(ceil_fraction(Fraction(a*modulus+c, 1024)),
                  floor_fraction(Fraction(b*modulus+d, 1024)))
                 for (a, b), c, d in zip(LIMITING_ENDPOINTS,
                                         LOWER_CORRECTIONS, UPPER_CORRECTIONS)]
    assert original == converted
    for (lo, hi), (a, b) in zip(converted, LIMITING_ENDPOINTS):
        assert Fraction(a, 1024) < Fraction(lo, modulus) <= Fraction(hi, modulus) < Fraction(b, 1024)
    return converted


def limiting_coset_control():
    modulus = 17
    subgroup = {pow(4, j, modulus) for j in range(4)}
    assert subgroup == {1, 4, 13, 16}
    assert 16 in subgroup and 3*pow(5, -1, modulus) % modulus == 4
    cosets = [{factor*k % modulus for k in subgroup} for factor in (-3, 3, 5)]
    assert cosets[0] == cosets[1] == cosets[2] == {3, 5, 12, 14}
    points = [Fraction(n, modulus) for n in sorted(cosets[0])]
    intervals = [(Fraction(a, 1024), Fraction(b, 1024)) for a, b in LIMITING_ENDPOINTS]
    assert all(not lo <= x <= hi for x in points for lo, hi in intervals)
    margin = min(abs(x-end) for x in points for interval in intervals for end in interval)
    assert margin == Fraction(97, 17408)
    assert Fraction(25, 4624) < margin
    return {'modulus': 17, 'subgroup': sorted(subgroup), 'coset': sorted(cosets[0]),
            'limiting_interval_margin': str(margin),
            'qualifying_modulus': False,
            'failed_hypotheses': ['N is not 5 modulo 16', 'P is not 2 modulo 4',
                                  'm is below the finite local theorem size threshold']}


def prefix_control(q):
    modulus = 17*4**q+5
    m = (modulus-9)//4
    assert q >= 2 and modulus % 16 == 5 and m % 4 == 3 and m >= 67
    assert Fraction(m) >= 9*Fraction(m, 16)+24
    assert modulus % 12 == 1 and modulus % 5 in (2, 3)
    finite = finite_intervals(modulus)
    limiting = [(Fraction(a, 1024), Fraction(b, 1024)) for a, b in LIMITING_ENDPOINTS]
    margin = Fraction(97, 17408)
    rows = []
    for j in range(2*q-1):
        row = {'j': j, 'residues': {}}
        for a in (3, 5):
            residue = a*pow(4, j, modulus) % modulus
            x = Fraction(residue, modulus)
            assert all(not lo <= residue <= hi for lo, hi in finite)
            assert all(not lo <= x <= hi for lo, hi in limiting)
            assert all(not lo <= (-residue) % modulus <= hi for lo, hi in finite)
            if j < q:
                assert residue == a*4**j
                assert x < Fraction(5, 68) < Fraction(113, 1024)
            else:
                r = j-q
                approximate = Fraction(a*pow(4, r, 17) % 17, 17)
                error = Fraction(5*a*4**r, 17*modulus)
                assert 0 < error < Fraction(25, 4624) < margin
                assert x == approximate-error and 0 < x < 1
            row['residues'][str(a)] = residue
        rows.append(row)
    ratio = 3*pow(5, -1, modulus) % modulus
    symbols = {'3': jacobi(3, modulus), '5': jacobi(5, modulus),
               '3/5': jacobi(ratio, modulus)}
    assert symbols == {'3': 1, '5': -1, '3/5': -1}
    return {'q': q, 'N': modulus, 'm': m, 'finite_intervals': finite,
            'last_avoiding_index_checked': 2*q-2, 'rows': rows,
            'jacobi_symbols': symbols, 'odd_root_relation_excluded': True}


def main():
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    coset = limiting_coset_control()
    prefixes = [prefix_control(q) for q in (2, 3, 5, 10, 20)]
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    sources = (BASELINE, NOTE, SCRIPT, 'docs/odd-pulse-robust-interval-union.md')
    report = {
        'status': 'short_orbit_cover_obstruction_controls_passed',
        'baseline_sha256': BASELINE_SHA,
        'limiting_region_endpoints_over_1024': LIMITING_ENDPOINTS,
        'limiting_coset_control': coset,
        'selected_prefix_controls': prefixes,
        'unbounded_prefix_avoidance_proved_in_note': True,
        'unbounded_odd_root_exclusion_proved_in_note': True,
        'qualifying_extinction_counterexample_asserted': False,
        'all_actual_odd_root_cosets_proved_to_meet_region': False,
        'raw_pulse_replay_performed': False,
        'archived_suites_rerun': False,
        'broad_base_scan_performed': False,
        'source_sha256': {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources},
    }
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], 'selected_moduli_checked': len(prefixes),
                      'two_numerator_residues_checked': 2*sum(len(p['rows']) for p in prefixes)}))


if __name__ == '__main__':
    main()
