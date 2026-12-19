"""Exact local controls for the enlarged robust pulse interval union."""
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import ceil, floor, gcd
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_pulse_root_window import decode_reference
from scripts.validate_odd_single_critical_depth import integer_columns

BASELINE = 'results/character_pulse_checkpoint_verification.json'
BASELINE_SHA = '967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7'
REPORT = 'results/odd_pulse_robust_interval_union.json'


def norm(row):
    return row[4]+row[2]-row[3]


def full_fibers(base, values):
    return {(a, d, e, f, value-e+f) for value in values
            for a, d, e, f in product((0, 1), repeat=4)
            if 0 <= value-e+f < base}


def reference_window(m, c, r, complemented=False):
    modulus = 4*m+9
    w = r+(2*m+6 if c == 0 else 2)
    if complemented:
        w = -w % modulus
    rows = [decode_reference(m, w*pow(-2, j, modulus) % modulus) for j in range(4)]
    if any(not 1 <= rr < 2*m for _, _, rr in rows):
        raise ValueError('a strictly interior reference segment is required')
    constants = []
    for j in range(3):
        cc, dd, rr = rows[j]
        D = rows[j+1][1]
        constants.append(3*m+1-m*dd-rr-cc-D if j % 2 == 0
                         else m-1-rr+(3*m+2)*dd)
    return rows, constants


def local_controls():
    summary = {'parameter_cases': 0, 'complete_raw_sources': 0,
               'raw_edges': 0, 'initial_boundary_sources': 0,
               'initial_exceptional_sources': 0, 'intermediate_boundary_rows': 0,
               'lower_reference_cases': 0, 'upper_reference_cases': 0}
    parameters = []
    for m in (55, 59, 67, 127, 255, 443):
        base = 2*m+1
        for S in sorted({m//16, (m-24)//9}):
            assert S >= 1 and m >= 9*S+24
            lo, hi = ceil(Fraction(7*m+S-6, 16)), floor(Fraction(11*m-S-8, 16))
            case_count = 0
            for c in (0, 1):
                for r in range(lo, hi+1):
                    try:
                        refs, constants = reference_window(m, c, r)
                    except ValueError:
                        continue
                    lower = 2*r+c <= m-2
                    assert lower or 2*r+c >= m
                    assert refs[1][:2] == ((0, 1) if lower else (0, 0))
                    assert refs[2][:2] == ((1, 1) if lower else (0, 0))
                    for s in range(-S, S+1):
                        if s % 4 != 3:
                            continue
                        values = {r+(s+h*m)//2 for h in range(-9, 10, 2)
                                  if -1 <= r+(s+h*m)//2 <= base}
                        assert values
                        for complemented in (False, True):
                            actual_values = {2*m-v for v in values} if complemented else values
                            _, Cs = reference_window(m, c, r, complemented)
                            assert Cs == ([3*m-C for C in constants] if complemented else constants)
                            frontier = full_fibers(base, actual_values)
                            summary['complete_raw_sources'] += len(frontier)
                            summary['initial_boundary_sources'] += sum(norm(row) in (-1, 0, 2*m, base) for row in frontier)
                            summary['initial_exceptional_sources'] += sum(norm(row) in (-1, base) for row in frontier)
                            for C in Cs:
                                following = set()
                                for source in frontier:
                                    for y in (C, C+m):
                                        for _, target in integer_columns(base, source, y):
                                            following.add(target)
                                            summary['raw_edges'] += 1
                                frontier = following
                                summary['intermediate_boundary_rows'] += sum(norm(row) in (-1, 0, 2*m, base) for row in frontier)
                            assert not frontier, (m, S, c, r, s, complemented)
                            summary['parameter_cases'] += 1
                            summary['lower_reference_cases' if lower else 'upper_reference_cases'] += 1
                            case_count += 1
                    integer_columns.cache_clear()
            parameters.append({'m': m, 'memory_bound': S, 'r_interval': [lo, hi],
                               'complete_fiber_cases': case_count})
    assert summary['initial_exceptional_sources'] > 0
    assert summary['intermediate_boundary_rows'] > 0
    return summary, parameters


def residue_counterexample():
    m, S, c, r, s = 443, 27, 0, 275, 17
    base = 2*m+1
    assert s % 4 == 1 and abs(s) <= S and m >= 9*S+24
    assert Fraction(7*m+S-6, 16) <= r <= Fraction(11*m-S-8, 16)
    refs, constants = reference_window(m, c, r)
    values = [505, 550, 887, 228]
    selected = [constants[0], constants[1]+m, constants[2]]
    assert selected == [1055, 549, 1115]
    paths = {row: [row] for row in full_fibers(base, {values[0]})}
    inputs = {}
    for j, y in enumerate(selected):
        following = {}
        for source, history in paths.items():
            for x, target in integer_columns(base, source, y):
                if norm(target) == values[j+1]:
                    following.setdefault(target, history+[target])
                    inputs.setdefault((source, target, y), x)
        paths = following
        assert paths
    history = next(iter(paths.values()))
    edges = [{'output': y, 'input': inputs[(history[j], history[j+1], y)],
              'source': history[j], 'target': history[j+1]}
             for j, y in enumerate(selected)]
    integer_columns.cache_clear()
    return {'m': m, 'memory_bound': S, 'reference_c': c, 'reference_r': r,
            'invalid_seed_memory': s, 'normalized_path': values,
            'complete_raw_witness': edges, 'seed_reachability_asserted': False}


def counting_controls():
    controls = []
    for modulus in (1781, 2917, 6661, 12037):
        m = (modulus-9)//4
        assert 4*m+9 == modulus and m % 4 == 3
        S = Fraction(m, 16)
        lo, hi = ceil((7*m+S-6)/16), floor((11*m-S-8)/16)
        first = set(range(lo+2, hi+3))
        second = {w+2*m+4 for w in first}
        intervals = [first, second, {-w % modulus for w in first}, {-w % modulus for w in second}]
        fatal = set().union(*intervals)
        assert len(fatal) == sum(map(len, intervals))
        assert fatal == {-w % modulus for w in fatal}
        assert len(fatal) >= Fraction(31*modulus-855, 128)
        orbit = []
        w = -3 % modulus
        while not orbit or w != orbit[0]:
            orbit.append(w)
            w = 4*w % modulus
        P = len(orbit)
        if P % 2 or pow(4, P//2, modulus) != modulus-1:
            continue
        full = sum(w in fatal for w in orbit)
        half = sum(w in fatal for w in orbit[:P//2])
        assert full == 2*half
        assert orbit[P//2-1] not in fatal and orbit[P//2-2] not in fatal
        usable = sum(w in fatal for w in orbit[:P//2-3])
        assert usable >= half-1
        controls.append({'modulus': modulus, 'subgroup_order': P,
                         'interval_lengths': [len(x) for x in intervals],
                         'unit_count': sum(gcd(w, modulus) == 1 for w in fatal),
                         'full_coset_hits': full, 'half_coset_hits': half,
                         'usable_even_phase_hits': usable})
    assert len(controls) == 4
    return controls


def main():
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    cutoff = 2**52
    assert Fraction(31, 128)-Fraction(855, 128*cutoff)-Fraction(4, 2**26) > Fraction(6, 25)
    assert Fraction(4*4, 1)/Fraction(6, 25) == Fraction(200, 3)
    assert Fraction(4, 1)/Fraction(6, 25) == Fraction(50, 3)
    summary, parameters = local_controls()
    counterexample = residue_counterexample()
    counting = counting_controls()
    names = ('docs/odd-pulse-robust-interval-union.md',
             'scripts/validate_odd_pulse_robust_interval_union.py',
             'docs/odd-pulse-lifted-memory.md', 'docs/odd-pulse-logarithmic-transient.md',
             'docs/odd-two-critical-reset.md', 'lychrelf/odd_pulse_root_window.py',
             'scripts/validate_odd_single_critical_depth.py',
             'docs/odd-pulse-conductor-refinement.md',
             'docs/odd-pulse-conductor-refinement-review.md')
    result = {'status': 'expanded_robust_interval_and_antipodal_counting_verified',
              'summary': summary, 'local_parameters': parameters,
              'invalid_residue_counterexample': counterexample,
              'antipodal_counting_controls': counting,
              'global_corollary': 'N>=2^52 and L>(200/3)*sqrt(N)*(1+ln N)+50/3',
              'source_sha256': {n: sha256((ROOT/n).read_bytes()).hexdigest() for n in names},
              'baseline_sha256': BASELINE_SHA,
              'all_prior_boundary_histories_allowed': True,
              'intermediate_ordinary_boundary_targets_allowed': True,
              'unconditional_all_odd_base_extinction_asserted': False,
              'ordinary_lychrel_existence_asserted': False}
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], **summary,
                      'antipodal_counting_controls': len(counting)}))


if __name__ == '__main__':
    main()
