"""Bounded local controls for the unbounded centered-window construction.

No root-to-seed search or full tail replay is performed.  The family theorem
is proved in the accompanying note, rather than extrapolated from these checks.
"""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.odd_pulse_root_window import constant, odd_local_path
from scripts.validate_odd_single_critical_depth import integer_columns

BASELINE = 'results/root_window_checkpoint_verification.json'
BASELINE_SHA = '9c498b82c2fe2c9840716b75820343c7bc33fe669e498ea101708c5fdbd1d80e'


def local_formal_memory(rows, phase, root_memory):
    """Extend an independently evaluated exact root memory within the window."""
    by_offset = {row['offset']: row for row in rows}
    formal = {0: root_memory}

    def epsilon(offset):
        c, d, _ = by_offset[offset]['reference']
        _, D, _ = by_offset[offset+1]['reference']
        return 1-2*d if (phase+offset) % 2 == 0 else c+D-1

    for offset in range(max(by_offset)):
        formal[offset+1] = -formal[offset]+2*epsilon(offset)
    for offset in range(-1, min(by_offset)-1, -1):
        formal[offset] = -formal[offset+1]+2*epsilon(offset)
    return formal


def raw_control(correction):
    """One actual reference window, restarted with a specified correction."""
    base, m, phase, radius = 3327, 1663, 661, 2
    N, n = 6661, 329
    numerator = 12*4**n-5
    assert numerator % N == 0
    Q = numerator//N
    assert Q % 4 == 3
    B = 3*4**n//N
    assert B == (Q-3)//4
    remaining, ell = B, 0
    while remaining:
        ell += (remaining % 4) % 2
        remaining //= 4
    root_memory = -4*n+8*ell+3
    assert ell == 164 and root_memory == -1
    assert (-3*pow(-2, phase-2, N)) % N == 5*pow(2, -1, N) % N

    rows = odd_local_path(m, radius)
    formal = local_formal_memory(rows, phase, root_memory)
    delta = 4*correction
    shifted = []
    for row in rows:
        offset = row['offset']
        sign = 1 if offset % 2 == 0 else -1
        memory = row['memory']+sign*delta
        rho = row['rho']+sign*(delta//2)
        assert 1 <= rho <= 2*m-1
        assert memory-formal[offset] == 4*sign*correction
        kappa = (phase+offset-2)//3
        assert abs(correction) <= kappa
        assert 2*rho == 2*row['reference'][2]+memory+row['height']*m
        shifted.append(dict(row, rho=rho, memory=memory,
                            absolute_relative_phase=phase+offset,
                            formal_memory=formal[offset], correction=sign*correction,
                            correction_bound=kappa))

    source = (0, 0, 0, 0, shifted[0]['rho'])
    witness = [{'phase': phase-radius, 'raw_row': list(source)}]
    for row, following in zip(shifted, shifted[1:]):
        output = constant(m, row['offset'], 1)+row['output_bit']*m
        assert row['rho']+following['rho'] == output
        targets = sorted((x, target) for x, target in integer_columns(base, source, output)
                         if target[4]+target[2]-target[3] == following['rho'])
        assert targets
        input_symbol, target = targets[0]
        assert target[2]-source[3] == 0
        witness.append({'phase': following['absolute_relative_phase'],
                        'previous_output': output, 'emitted_input': input_symbol,
                        'second_carry_switch': 0, 'raw_row': list(target)})
        source = target
    integer_columns.cache_clear()
    return {'base': base, 'exponent': 1, 'radius': radius, 'root_phase': phase,
            'root_sign': 1, 'root_formal_memory': root_memory,
            'odd_base_four_digit_count': ell, 'quotient_n': n,
            'root_correction': correction, 'window': shifted, 'raw_witness': witness,
            'seed_reachability_asserted': False}


def main():
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    # Coefficients of u, W and 1 in m/4-W-9/2 minus the shift bound.
    margin = (Fraction(6661, 16)-370,
              -1-Fraction(2, 3), Fraction(-9, 16)-Fraction(9, 2)-Fraction(1, 3))
    assert margin == (Fraction(741, 16), Fraction(-5, 3), Fraction(-259, 48))
    assert tuple(48*x for x in margin) == (2223, -80, -259)
    assert Fraction(2, 3)*1110 == 740

    controls = [raw_control(correction) for correction in (0, -50, 50)]
    sources = (BASELINE, 'docs/odd-root-centered-compatibility.md',
               'scripts/validate_odd_root_centered_compatibility.py',
               'docs/odd-pulse-root-window.md', 'docs/odd-pulse-critical-root-cocycle.md',
               'lychrelf/odd_pulse_root_window.py',
               'scripts/validate_odd_single_critical_depth.py',
               'results/odd_pulse_critical_root_cocycle.json')
    report = {
        'status': 'bounded_odd_root_centered_compatibility_controls_passed',
        'baseline_sha256': BASELINE_SHA,
        'unbounded_shift_margin': '(2223u-80W-259)/48',
        'controls': controls,
        'raw_selected_paths_checked': 3,
        'raw_columns_checked': 12,
        'actual_seed_reachability_proved': False,
        'full_root_or_tail_scan_performed': False,
        'uniform_extinction_disproved': False,
        'ordinary_lychrel_existence_asserted': False,
        'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
    }
    output = ROOT/'results/odd_root_centered_compatibility.json'
    output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: report[key] for key in
                      ('status', 'raw_selected_paths_checked', 'raw_columns_checked')}))


if __name__ == '__main__':
    main()
