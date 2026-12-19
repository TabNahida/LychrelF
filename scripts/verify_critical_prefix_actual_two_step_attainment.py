#!/usr/bin/env python3
"""Uniform one-digit closure proof and independent actual two-map controls.

The literal controls were independently written from the frozen report.
They do not call the prior constructor, Q implementation, or summary API.
"""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import root_cycle

NOTE = 'docs/critical-prefix-actual-two-step-attainment.md'
SCRIPT = 'scripts/verify_critical_prefix_actual_two_step_attainment.py'
REPORT = 'results/critical_prefix_actual_two_step_attainment.json'
FROZEN = 'results/critical_prefix_two_predecessor_projection.json'
BASES = (51, 65, 75, 147, 515)


def combine(*terms):
    return tuple(sum(term[i] for term in terms) for i in range(2))


def scale(factor, term):
    return tuple(factor*x for x in term)


def nonnegative(expression):
    slope, constant = expression
    assert slope >= 0 and 4*slope+constant >= 0
    return dict(expression=expression, slope=slope, value_at_four=4*slope+constant)


def digit_checks(digit):
    return [nonnegative(digit), nonnegative(combine((2, 0), scale(-1, digit)))]


def uniform_certificate():
    """Affine identities and inequalities for every integer m>=4."""
    base = (2, 1)
    records = []
    for kind, a, d in product(('A', 'D'), (0, 1), (0, 1)):
        f, delta = int(kind == 'A'), a ^ d
        if f:
            c = (1, -a) if d == 0 else (2, 0)
            v, o = (2, -delta), (2, -2*delta)
            endpoints = ((2, -1), (1, -1))
        else:
            c = (0, 0) if d == 0 else (1, 1-a)
            v, o = (0, delta), (0, 2*delta)
            endpoints = ((0, 1), (1, 1))
        assert combine(scale(2, c), (0, a), scale(-d, base)) == v
        assert combine(scale(2, v), (0, f), scale(-f, base)) == o
        checks = {name: digit_checks(value) for name, value in (('c', c), ('v', v), ('o', o))}
        ending_checks = []
        for k in endpoints:
            gap = (combine(o, k, scale(-1, base)) if f else
                   combine(base, (0, -2), scale(-1, o), scale(-1, k)))
            ending_checks.append(dict(k=k, digit_bounds=digit_checks(k),
                                      required_first_carry=f, carry_gap=nonnegative(gap)))
        records.append(dict(critical_class=kind, a=a, d=d, f=f, delta=delta,
                            center=c, first_residue=v, second_residue=o,
                            digit_bounds=checks, endpoint_checks=ending_checks))
    # With an empty source center, the endpoint-N next center is one digit.
    empty = []
    for kind, incoming, k, outgoing, residue, required in (
        ('A', 0, (1, -1), 0, (2, -2), 1),
        ('D', 1, (1, 1), 1, (0, 2), 0)):
        assert combine(scale(2, k), (0, incoming), scale(-outgoing, base)) == residue
        assert outgoing != required
        empty.append(dict(critical_class=kind, incoming=incoming, digit=k,
                          actual_first_carry=outgoing, required_first_carry=required,
                          residual_digit=residue, residual_bounds=digit_checks(residue)))
    assert len(records) == 8
    return dict(domain='all integer m>=4', cases=records, empty_center_obstruction=empty)


def reversal(value, width, base):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = result*base+digit
    assert value == 0
    return result


def digits(value, width, base):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return result


def integer_q(value, width, base):
    first = value+reversal(value, width, base)
    assert first < base**width
    return first+reversal(first, width, base)+1, width+1


def raw_path(word, base, pair_count):
    """Reconstruct actual carries independently from literal digits."""
    n = len(word)
    first_carries, second_carries, first, second = [0], [1], [], []
    for i in range(n):
        carry, digit = divmod(word[i]+word[n-1-i]+first_carries[-1], base)
        first_carries.append(carry)
        first.append(digit)
    assert first_carries[-1] == 0
    for i in range(n):
        carry, digit = divmod(first[i]+first[n-1-i]+second_carries[-1], base)
        second_carries.append(carry)
        second.append(digit)
    return [(first_carries[i], first_carries[n-i], second_carries[i], second_carries[n-i],
             second_carries[-1] if i == 0 else second[n-i])
            for i in range(pair_count+1)]


def observe(word, stationary):
    radial = [word[i]+word[-1-i] for i in range(len(word)//2)]
    exact = next((i for i, x in enumerate(radial) if x != stationary[i % len(stationary)]), len(radial))
    return exact, radial


def independent_integer_controls():
    """Read the old construction, attach the new center, compute Q twice."""
    old = json.loads((ROOT/FROZEN).read_text())
    rows, columns = [], 0
    for base_record in old['complete_bounded_projection_controls']:
        base = base_record['base']
        if base not in BASES:
            continue
        m, j = base//2, base_record['first_critical_index']
        p, critical_cut = j+2, j+1
        target = base_record['target']
        stationary = [row['input_symbol'] for row in root_cycle(base)]
        controls = []
        for index, control in enumerate(base_record['constructive_and_literal_controls']):
            W, C = control['predecessor'], control['intermediate']
            a, d, e, f, k = control['constructive_carry_states'][-1]
            assert e == f
            center = (m-a if d == 0 else 2*m) if f else (0 if d == 0 else m+1-a)
            assert 0 <= center < base
            low = [min(x, base-1) for x in W]
            high = [x-y for x, y in zip(W, low)]
            word = low+[center]+high[::-1]
            initial = sum(x*base**i for i, x in enumerate(word))
            states = [(initial, len(word))]
            for _ in range(2):
                columns += 2*states[-1][1]
                states.append(integer_q(*states[-1], base))
            words = [digits(value, width, base) for value, width in states]
            observations = [observe(w, stationary) for w in words]
            exact = [row[0] for row in observations]
            assert observations[1][1][:p] == C and observations[2][1][:p] == target
            first_path, second_path = (raw_path(w, base, p) for w in words[:2])
            assert first_path == [tuple(x) for x in control['constructive_carry_states']]
            delta = a ^ d
            dd, v = divmod(2*center+a, base)
            ff, o = divmod(2*v+e, base)
            assert (dd, ff) == (d, f)
            assert v == (2*m-delta if f else delta)
            assert o == (2*m-2*delta if f else 2*delta)
            next_center = words[1][p:-p]
            assert next_center == [o, k]
            assert (sum(next_center) >= base if f else sum(next_center) <= base-2)
            fresh = C != target
            assert (exact[1] < p) == fresh
            if fresh:
                assert exact[0] < p and exact[1] <= critical_cut-2 and exact[2] >= critical_cut+1
            controls.append(dict(frozen_word_index=index, intermediate_prefix=C, source_pair_prefix=W,
                                 source_tail_digit=center, first_terminal_state=(a,d,e,f,k),
                                 second_terminal_state=second_path[-1], tail_first_residue=v,
                                 tail_second_residue=o, next_tail_digits=next_center,
                                 states=[dict(value=value, retained_width=width, digits_low_first=w)
                                         for (value, width), w in zip(states, words)],
                                 exact_stationary_prefix_lengths=exact,
                                 radial_profiles=[row[1] for row in observations],
                                 fresh_target_entry_at_second_map=fresh,
                                 target_retention_at_second_map=not fresh,
                                 second_map_crosses_critical_cut=fresh,
                                 second_map_prefix_growth=exact[2]-exact[1],
                                 first_raw_carry_path=first_path, second_raw_carry_path=second_path))
        rows.append(dict(base=base, critical_class=base_record['critical_class'], critical_index=j,
                         critical_cut=critical_cut, target_pair_count=p,
                         ell=base_record['preceding_unequal_run'], controls=controls,
                         source_width=2*p+1, intermediate_width=2*p+2, output_width=2*p+3,
                         fresh_entries=sum(x['fresh_target_entry_at_second_map'] for x in controls),
                         retentions=sum(x['target_retention_at_second_map'] for x in controls)))
    count = sum(len(row['controls']) for row in rows)
    assert count == 42 and columns == 3828
    return dict(bases=rows, controls=count, literal_Q_maps=2*count, literal_addition_columns=columns,
                fresh_entries=sum(row['fresh_entries'] for row in rows),
                retentions=sum(row['retentions'] for row in rows),
                frozen_source=FROZEN, frozen_source_sha256=sha256((ROOT/FROZEN).read_bytes()).hexdigest())


def main():
    sources = (NOTE, SCRIPT, FROZEN, 'docs/critical-prefix-two-predecessor-projection.md',
               'docs/odd-stationary-preimages.md', 'docs/odd-live-preimage-strips.md',
               'lychrelf/auxiliary_stationary_rays.py')
    certificate, controls = uniform_certificate(), independent_integer_controls()
    report = dict(status='passed', theorem_domain='stationary-positive odd b>5 with a critical site',
                  actual_projection_equal_to_frozen_list=True,
                  constructed_initial_width='2p+1, p=first critical index+2',
                  uniform_center_certificate=certificate, independent_integer_controls=controls,
                  endpoint_N_empty_center_impossible=True,
                  empty_center_lower_bound_scope='initial width at least 2p; endpoint-N intermediates only',
                  all_initial_widths_attained_asserted=False, compatible_longer_paths_asserted=False,
                  short_kernel_ancestry_asserted=False, ordinary_lychrel_claim_asserted=False,
                  source_sha256={path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources})
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='passed', uniform_cases=len(certificate['cases']),
                          actual_two_step_controls=controls['controls'],
                          literal_Q_maps=controls['literal_Q_maps'],
                          addition_columns=controls['literal_addition_columns'],
                          fresh_entries=controls['fresh_entries'], retentions=controls['retentions']), indent=2))


if __name__ == '__main__':
    main()
