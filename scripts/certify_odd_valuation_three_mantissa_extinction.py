"""Certify exact mantissa selection and selected complete normalized P1 tails.

The written irrational-rotation and finite-boundary proofs establish the
unbounded theorems. Finite controls do not replace those proofs.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_pulse_memory import normalized_inverse
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/higher_valuation_checkpoint_verification.json'
BASELINE_SHA = '75d9c9640863a8f67698bb08850a07855022e2c99a33ef1bc613dc810dc3a6e7'
NOTE = 'docs/odd-valuation-three-mantissa-extinction.md'
CERTIFICATE = 'results/odd_valuation_three_mantissa_extinction_certificate.json'
CONTROL_EXPONENTS = (167, 276, 398, 507)
SOURCES = (BASELINE, NOTE, 'scripts/certify_odd_valuation_three_mantissa_extinction.py',
           'lychrelf/odd_pulse_memory.py', 'docs/auxiliary-stationary-rays.md',
           'docs/odd-valuation-three-local-windows.md',
           'results/odd_valuation_three_local_windows_validation.json',
           'docs/odd-valuation-three-memory-window.md',
           'results/odd_valuation_three_memory_window_validation.json',
           'docs/odd-valuation-three-local-memory-mathematical-review.md',
           'docs/odd-higher-valuation-arithmetic-pulse-obstructions.md',
           'docs/odd-higher-valuation-arithmetic-pulse-obstructions-review.md',
           'docs/odd-higher-valuation-short-entry-review.md',
           'docs/odd-interval-pulses.md', 'docs/odd-interval-centers.md')


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def select(N):
    q, t = 3, 0
    while 1024*q < 179*N:
        q *= 4
        t += 1
    return t if 1024*q <= 181*N else None


def decode(m, w):
    """Decode only ordinary stationary classes, without enumerating the root."""
    if 2 <= w <= m+1:
        c, d, k = 1, 0, w-1
    elif m+3 <= w <= 2*m+3:
        c, d, k = 1, 1, w-3
    elif 2*m+6 <= w <= 3*m+6:
        c, d, k = 0, 0, w-2*m-6
    elif 3*m+8 <= w <= 4*m+8:
        c, d, k = 0, 1, w-2*m-8
    else:
        raise AssertionError(('not an ordinary reference', w))
    return c, d, k, k+d-c


def frontier(states):
    return {'count': len(states), 'sha256': sha256(
        json.dumps(sorted(states), separators=(',', ':')).encode()).hexdigest()}


def arithmetic_record(k, t):
    N = 7021*2401**k
    q = 3*4**t
    j, S = 2*t+2, 12*t+1
    assert N % 32 == 13 and t >= 5
    assert 179*N <= 1024*q <= 181*N
    assert N >= 36*S+105
    assert 22*N+8*S+122 <= 128*q <= 23*N-4*S+1
    coordinates = [N-q, 2*q, N-4*q, 8*q-N, 3*N-16*q]
    ranges = [(843, 845), (358, 362), (300, 308), (408, 424), (176, 208)]
    for w, (lo, hi) in zip(coordinates, ranges):
        assert lo*N <= 1024*w <= hi*N
        assert w != (N+5)//2
    return {'k': k, 't': t, 'N': str(N), 'base': str((N-7)//2),
            'stationary_pair_count': str(696*7**(4*k)), 'N_bits': N.bit_length(),
            'window_start': j, 'extinction_bound': j+4, 'incoming_memory_budget': S,
            'lower_band_margin': str(128*q-22*N-8*S-122),
            'upper_band_margin': str(23*N-4*S+1-128*q),
            'size_margin': str(N-36*S-105),
            'window_coordinates': list(map(str, coordinates))}


def tail_control(k, t):
    record = arithmetic_record(k, t)
    N, base = int(record['N']), int(record['base'])
    m, end = base//2, record['extinction_bound']
    references = []
    w = N-3
    for phase in range(2, end+1):
        ref = decode(m, w)
        assert 1 <= ref[3] <= 2*m-1
        assert w != (N+5)//2
        references.append(ref)
        w = -2*w % N
    states = {(0, 0, e, (m-1)//2) for e in (0, 1)}
    layers = [{'phase': 2, **frontier(states)}]
    a = d = 0
    for phase in range(2, end):
        following_r = references[phase-1][3]
        A, D = d, (following_r-a) % 2
        C = (following_r-a-D)//2+base*d
        states = {target for row in states for y in (C, C+m)
                  for _, target in normalized_inverse(base, row, y)}
        normalized_inverse.cache_clear()
        a, d = A, D
        layers.append({'phase': phase+1, **frontier(states)})
        if not states:
            break
    assert not states
    record.update(layers=layers, exact_first_empty_phase=layers[-1]['phase'],
                  maximum_normalized_frontier=max(row['count'] for row in layers),
                  full_stationary_root_enumerated=False)
    return record


def exact_margin_obligations():
    xlo, xhi = F(179, 1024), F(181, 1024)
    assert 128*xlo-22 == 23-128*xhi == F(3, 8)
    assert F(3072, 181) > 16
    # At t=5 and under t -> t+1, 16*4^t >= 432*t+141 persists.
    assert 16*4**5-432*5-141 > 0
    # Four times the previous linear lower bound exceeds the next one.
    assert 4*(432*5+141)-(432*6+141) > 0
    assert 44*61-661 > 0 and 76*61+323 > 0
    assert F(192, 181) > 1 and F(192, 179) < 4
    return {'band_margin_fraction_of_N': '3/8',
            'exponential_lower_coefficient': '3072/181',
            't_lower_bound': 5, 'S_lower_bound': 61,
            'linear_size_bound': 'N>=432*t+141',
            'lower_band_reduced_margin': '(44*S-661)/8',
            'upper_band_reduced_margin': '(76*S+323)/8',
            'mantissa_interval': ['192/181', '192/179']}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2269
    selection = []
    for k in range(1001):
        N = 7021*2401**k
        t = select(N)
        if t is not None:
            selection.append({'k': k, 't': t, 'N_bits': N.bit_length()})
    assert [r['k'] for r in selection] == [167, 276, 398, 507, 616, 738, 847, 969]
    index = {row['k']: row['t'] for row in selection}
    controls = [tail_control(k, index[k]) for k in CONTROL_EXPONENTS]
    data = {'schema': 'odd-valuation-three-mantissa-extinction-v1',
            'status': 'exact_selection_margins_and_normalized_tail_controls_passed',
            'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
            'preserved_non_overview_direct_bindings': 2269,
            'family': 'N=7021*2401^k, k>=0; exactly one critical A, valuation three',
            'selection_predicate': '179*N<=1024*(3*4^t)<=181*N for an integer t>=0',
            'infinitely_many_selected_exponents_proved_by': 'Irrational rotation; written proof in '+NOTE,
            'all_family_members_claimed_selected': False,
            'unrestricted_P1_double_predecessor_empty_for_selected_family': True,
            'conditional_first_entry_bound_for_selected_family': 3,
            'minimum_initial_width_for_selected_family': '2L',
            'all_width_growth_bound_for_selected_family': 'n>=2L+(2L-3)*(d-1)',
            'arbitrary_auxiliary_termination_asserted': False,
            'ordinary_lychrel_construction_asserted': False,
            'finite_controls_used_as_infinitude_or_all_width_proof': False,
            'all_valuation_three_P1_double_extinction_asserted': False,
            'selection_range': [0, 1000], 'selected_exponents': selection,
            'exact_margin_obligations': exact_margin_obligations(), 'controls': controls,
            'summary': {'complete_tail_controls': len(controls),
                        'normalized_tail_columns': sum(len(c['layers'])-1 for c in controls),
                        'maximum_N_bits': max(c['N_bits'] for c in controls),
                        'maximum_normalized_frontier': max(c['maximum_normalized_frontier'] for c in controls)},
            'source_sha256': {p: digest(p) for p in SOURCES}}
    (ROOT/CERTIFICATE).write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps({'status': data['status'], **data['summary']}))


if __name__ == '__main__':
    main()
