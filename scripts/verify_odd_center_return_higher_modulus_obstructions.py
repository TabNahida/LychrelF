"""Exact controls for new higher-modulus and finite-window propositions."""
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
NOTE = 'docs/odd-center-return-higher-modulus-obstructions.md'
SCRIPT = 'scripts/verify_odd_center_return_higher_modulus_obstructions.py'
REPORT = 'results/odd_center_return_higher_modulus_obstructions.json'


def reverse(value, width, base):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base*result+digit
    assert value == 0
    return result


def Q(value, width, base):
    first = value+reverse(value, width, base)
    if first >= base**width:
        return None
    return first+reverse(first, width, base)+1


def value(digits, base):
    return sum(digit*base**i for i, digit in enumerate(digits))


def parity_controls():
    defined = undefined = 0
    for base in (2, 3, 5, 7, 9, 11):
        modulus = base**2-1
        for width in range(1, 5):
            for x in range(base**width):
                assert (reverse(x, width, base)-pow(base, width-1, modulus)*x) % modulus == 0
                output = Q(x, width, base)
                if output is None:
                    undefined += 1
                    continue
                coefficient = 4 if width % 2 else 2*(base+1)
                assert (output-coefficient*x-1) % modulus == 0
                defined += 1
    return dict(bases=[2, 3, 5, 7, 9, 11], widths=[1, 2, 3, 4],
                defined_inputs=defined, undefined_inputs=undefined)


def shell_and_target_controls():
    shell_cases = target_pairs = 0
    for m in range(1, 52, 2):
        if gcd(m, 3) != 1:
            continue
        base, modulus = 2*m+1, (2*m+1)**2-1
        A, C = 8*(base+1), 2*base+3
        for L in range(1, 10):
            radial_shift = pow(base, L, modulus)
            # All h obeying sigma=0 mod(b-1), with the exact two-step
            # commutation identity. These are congruence controls, not roots.
            candidates = [h for h in range(0, modulus, base-1)
                          if ((A-1)*h+C*(1-radial_shift)) % modulus == 0]
            assert candidates == [(1-radial_shift) % modulus]
            h = candidates[0]
            shell_cases += 1
            for T in range(1, 2*m, 2):
                output = (1+2*T*(base+1)) % modulus
                for step in range(2*L):
                    coefficient = 4 if step % 2 == 0 else 2*(base+1)
                    output = (coefficient*output+1) % modulus
                a = 16**L
                for U in range(1, 2*m, 2):
                    target = h+radial_shift*(1+2*U*(base+1))
                    full_congruence = (output-target) % modulus == 0
                    old_congruence = (U-a*T-(a-1)//3) % m == 0
                    assert full_congruence == old_congruence
                    target_pairs += 1
    return dict(odd_m_inclusive=[1, 51], restriction='gcd(3,m)=1',
                L_inclusive=[1, 9], shell_congruence_cases=shell_cases,
                D4_target_pairs=target_pairs,
                shell_cases_are_actual_stationary_roots=False)


def higher_modulus_controls():
    cases, examples = 0, []
    for base in (2, 3, 5, 7, 11, 147, 3507):
        for k in range(2, 10):
            width = 2*k+2
            for sign in (-1, 1):
                if k == 2 and sign == -1:
                    continue
                modulus = base**k+sign
                x = base if sign == -1 else base-1
                y = base**k+base-1 if sign == -1 else base**k+base
                assert y-x == modulus
                qx, qy = Q(x, width, base), Q(y, width, base)
                assert qx is not None and qy is not None
                assert qx == 2*(x+reverse(x, width, base))+1
                assert qy == 2*(y+reverse(y, width, base))+1
                predicted = -sign*2*pow(base, width-2, modulus)*(base**2-1) % modulus
                assert (qy-qx) % modulus == predicted != 0
                cases += 1
                if base == 3 and k == 3:
                    examples.append(dict(base=base, k=k, width=width,
                                         modulus=modulus, x=x, y=y,
                                         Qx=qx, Qy=qy, output_residue_difference=predicted))
    return dict(bases=[2, 3, 5, 7, 11, 147, 3507], k_inclusive=[2, 9],
                k2_minus_excluded=True, counterexample_pairs=cases, examples=examples)


def finite_window_controls():
    cases = same_residue_cases = 0
    for base in (3, 7, 11, 147, 3507):
        m = base//2
        for pairs in (1, 2, 5, 8, 16, 32, 64):
            width = 2*pairs+1
            for center in (0, m):
                source = [0]*pairs+[center]+[m]*pairs
                expected = ([0]*pairs+[1]+[base-1]*pairs+[0] if center == 0 else
                            [0]*pairs+[base-1]+[0]*pairs+[1])
                actual = Q(value(source, base), width, base)
                assert actual == value(expected, base)
                assert expected[0]+expected[-1] == int(center == m)
                cases += 1
            modulus = base**2-1
            zero_source = [0]*pairs+[0, 0, 0]+[m]*pairs
            other_source = [0]*pairs+[base-1, base-1, 0]+[m]*pairs
            assert (value(other_source, base)-value(zero_source, base)) % modulus == 0
            assert zero_source[:pairs] == other_source[:pairs]
            assert zero_source[-pairs:] == other_source[-pairs:]
            zero_output = [0]*pairs+[1, 0, 0]+[base-1]*pairs+[0]
            other_output = [0]*(pairs-1)+[1, 0, base-3, 0, 1]+[0]*(pairs-1)+[1]
            assert Q(value(zero_source, base), 2*pairs+3, base) == value(zero_output, base)
            assert Q(value(other_source, base), 2*pairs+3, base) == value(other_output, base)
            assert zero_output[0]+zero_output[-1] == 0
            assert other_output[0]+other_output[-1] == (2 if pairs == 1 else 1)
            same_residue_cases += 2
    return dict(bases=[3, 7, 11, 147, 3507], outer_window_pairs=[1, 2, 5, 8, 16, 32, 64],
                complete_output_words_checked=cases,
                same_b_squared_minus_one_residue_output_words_checked=same_residue_cases)


def main():
    report = dict(status='passed', parity_recurrence=parity_controls(),
                  shell_and_D4_equivalence=shell_and_target_controls(),
                  higher_modulus_counterexamples=higher_modulus_controls(),
                  finite_outer_window_counterexamples=finite_window_controls(),
                  universal_K3_five_pair_mismatch_decided=False,
                  new_graph_acyclicity_asserted=False,
                  historical_producers_replayed=False,
                  source_sha256={name: sha256((ROOT/name).read_bytes()).hexdigest()
                                 for name in (NOTE, SCRIPT)})
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
