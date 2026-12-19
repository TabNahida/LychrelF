"""Reproduce finite arithmetic exclusions for a local endpoint-hit family.

The complete bounded subgroup searches do not imply an exclusion for all
exponents. Endpoint paths start at the incoming pulse seed, not a Q root.
"""
from hashlib import sha256
from itertools import product
from math import gcd, isqrt
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_odd_single_critical_depth import integer_columns

REPORT = 'results/odd_pulse_threshold_family_exploration.json'


def subgroup_logs(modulus, targets):
    """Exact membership in <-2>; every group exponent has a representative <N."""
    width = isqrt(modulus)+1
    babies, residue = {}, 1
    for exponent in range(width):
        babies.setdefault(residue, exponent)
        residue = -2*residue % modulus
    giant_inverse = pow(pow(-2, width, modulus), -1, modulus)
    result = {}
    for name, target in targets.items():
        residue, answer = target % modulus, None
        for giant in range(width+1):
            if residue in babies:
                exponent = giant*width+babies[residue]
                if exponent < modulus:
                    answer = exponent
                    assert pow(-2, exponent, modulus) == target % modulus
                    break
            residue = residue*giant_inverse % modulus
        result[name] = answer
    return result


def endpoint_control(exponent):
    """Literal raw outer columns, retaining every fiber and carry choice."""
    m = 3*4**(exponent-1)-4*exponent+3
    base, stop = 2*m+1, 2*exponent-1
    frontier = {(1, 0, e, f, (m-1)//2-e+f)
                for e, f in product((0, 1), repeat=2)}
    layers = []
    for phase in range(2, stop+1):
        values = {row[4]+row[2]-row[3] for row in frontier}
        layers.append({'phase': phase, 'raw_rows': len(frontier),
                       'normalized_values': sorted(values),
                       'raw_sha256': sha256(json.dumps(sorted(frontier), separators=(',', ':')).encode()).hexdigest()})
        if phase == stop:
            assert base in values
            break
        assert values and not values & {-1, 0, 2*m, base}
        z = 3*2**(phase-2)
        C = m+1-z if phase % 2 else z-1
        frontier = {target for row in frontier for output in (C, C+m)
                    for _, target in integer_columns(base, row, output)}
    integer_columns.cache_clear()
    return {'first_boundary_phase': stop, 'endpoint': base, 'layers': layers,
            'root_to_seed_reachability_asserted': False}


def main():
    records = []
    for exponent in range(2, 21):
        modulus = 3*4**exponent-16*exponent+21
        base = (modulus-7)//2
        record = {'exponent': exponent, 'base': base, 'modulus': modulus,
                  'gcd_with_15': gcd(modulus, 15)}
        if record['gcd_with_15'] == 1:
            logs = subgroup_logs(modulus, {'minus_one': -1, 'five': 5,
                                           'critical_ratio': -10*pow(3, -1, modulus)})
            qualifies = (logs['minus_one'] is not None
                         and logs['critical_ratio'] is not None and logs['five'] is None)
            record.update({'subgroup_logs': logs, 'qualifies': qualifies})
        else:
            record.update({'subgroup_logs': None, 'qualifies': False,
                           'exclusion': 'root and critical coordinates have different gcd with modulus'})
        if exponent >= 3:
            record['raw_endpoint_control'] = endpoint_control(exponent)
        records.append(record)
    files = ('scripts/explore_odd_pulse_threshold_family.py',
             'docs/odd-pulse-scalar-transient-review.md',
             'scripts/validate_odd_single_critical_depth.py')
    result = {'scope': 'finite exponents 2 through 20 of the local threshold family',
              'all_exponent_arithmetic_exclusion_asserted': False,
              'uniform_endpoint_exclusion_asserted': False,
              'ordinary_lychrel_existence_asserted': False,
              'qualifying_members_found': sum(record['qualifies'] for record in records),
              'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in files},
              'records': records}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'records': len(records), 'raw_endpoint_controls': len(records)-1,
                      'qualifying_members_found': result['qualifying_members_found']}))


if __name__ == '__main__':
    main()
