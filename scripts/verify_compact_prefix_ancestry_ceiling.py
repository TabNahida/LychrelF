#!/usr/bin/env python3
"""Uniform two-row carry certificate for compact-prefix ancestry ceilings.

Only this producer's new report is written.  Affine branch checking is over
nonnegative integer orthants, not a finite parameter sample.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NOTE = 'docs/compact-prefix-ancestry-ceiling.md'
SCRIPT = 'scripts/verify_compact_prefix_ancestry_ceiling.py'
REPORT = 'results/compact_prefix_ancestry_ceiling.json'
ROOT_BITS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


class Affine(tuple):
    """Constant, J, V, U coefficients, with exact rational arithmetic."""
    def __new__(cls, value=0):
        if isinstance(value, (int, Fraction)):
            value = (value, 0, 0, 0)
        return tuple.__new__(cls, map(Fraction, value))

    def __add__(self, other):
        return Affine(a+b for a, b in zip(self, Affine(other)))

    __radd__ = __add__

    def __neg__(self):
        return Affine(-x for x in self)

    def __sub__(self, other):
        return self + -Affine(other)

    def __rsub__(self, other):
        return Affine(other) + -self

    def __mul__(self, scalar):
        return Affine(x*scalar for x in self)

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return Affine(x/scalar for x in self)

    def integral(self):
        return all(x.denominator == 1 for x in self)

    def fixed_parity(self):
        assert self.integral(), self
        assert all(int(x) % 2 == 0 for x in self[1:]), self
        return int(self[0]) % 2

    def nonnegative(self):
        return all(x >= 0 for x in self)

    def strictly_negative(self):
        return self[0] < 0 and all(x <= 0 for x in self[1:])

    def integers(self):
        assert self.integral(), self
        return tuple(map(int, self))


class Certificate:
    def __init__(self):
        self.counts = Counter()
        self.signs = set()

    def sign(self, expression, positive):
        if positive:
            assert expression.nonnegative(), expression
        else:
            assert expression.strictly_negative(), expression
        self.signs.add((positive, expression.integers()))

    def inverse(self, base, state, output):
        """All 16 next-carry choices, without alignment restrictions."""
        a, d, e, f, pending = state
        for A, D, E, F in product((0, 1), repeat=4):
            self.counts['raw_carry_choices'] += 1
            twice = output-pending-a-D-e+base*(A+d+E)
            if twice.fixed_parity():
                self.counts['fixed_odd_rejections'] += 1
                continue
            x = twice/2
            u, v = x+a-base*A, x+D-base*d
            low, high = u+v+e-base*E, u+v+F-base*f
            bounds = [x, 2*base-2-x]
            bounds += [bound for digit in (u, v, low, high)
                       for bound in (digit, base-1-digit)]
            failures = [v for v in bounds if v.strictly_negative()]
            if failures:
                self.counts['uniform_bound_rejections'] += 1
                self.sign(failures[0], False)
                continue
            # Every unrejected candidate is uniformly legal.  A branch whose
            # status changed within the orthant would fail this assertion.
            for bound in bounds:
                self.sign(bound, True)
            self.counts['uniform_legal_raw_edges'] += 1
            assert low+pending == output
            yield x, (A, D, E, F, high)

    def report(self):
        return dict(counts=dict(sorted(self.counts.items())),
                    unique_sign_certificates=[dict(nonnegative=positive,
                                                   coefficients=coefficients)
                                              for positive, coefficients in sorted(self.signs)],
                    ambiguous_branch_count=0)


def states_from_specs(R, specs):
    return set(((a, d, e, f, R-e+f),
                (A, D, E, F, sigma-E+F))
               for a, d, e, A, D, sigma in specs
               for f, E, F in product((0, 1), repeat=3))


def normalized(phase, t, m):
    return m+2-t if phase % 2 else m-2+t


def generic_states(phase, i, t, m):
    R = normalized(phase, t, m)
    residue = phase % 4
    if residue == 0:
        specs = [(1, 0, 0, 1, 0, m+t-i-2)]
    elif residue == 1:
        specs = [(0, 0, 1, 0, 0, (m-2*t+2*i+3)/2)]
    elif residue == 2:
        specs = [(0, 1, delta, 0, delta, t-i-2+m*delta)
                 for delta in (0, 1)]
    else:
        specs = [(1, 1, 0, 1, 1, (3*m-2*t+2*i+5)/2)]
    return states_from_specs(R, specs)


def serial_state(pair):
    return [list(state[:4])+[state[4].integers()] for state in pair]


def step(cert, base, sources, output):
    transitions = []
    following = set()
    for q, z in sorted(sources):
        for middle, Q in cert.inverse(base, q, output):
            for outer, Z in cert.inverse(base, z, middle):
                following.add((Q, Z))
                transitions.append(dict(source=serial_state((q, z)),
                                        target=serial_state((Q, Z)),
                                        middle_pair=middle.integers(),
                                        outer_pair=outer.integers()))
    return following, transitions


def affine_certificate():
    cert = Certificate()
    transient = []
    m = Affine((77, 0, 0, 8))
    base = 2*m+1
    roots = [(0, 0, 1, f, Affine(f)) for f in (0, 1)]
    current = set(product(roots, repeat=2))
    R = Affine(1)
    for i in range(1, 4):
        t = 5*2**(i-1)
        next_R = normalized(i, t, m)
        following, edges = step(cert, base, current, R+next_R)
        if i == 1:
            specs = [(0, 0, delta, 0, delta, (m-5)/2+m*delta)
                     for delta in (0, 1)]
        elif i == 2:
            specs = [(0, 1, 0, 0, 0, Affine(6)),
                     (0, 1, 1, 0, 1, m+6),
                     (0, 1, 1, 1, 0, Affine(6))]
        else:
            specs = [(1, 1, 0, 1, 1, (3*m-29)/2)]
        expected = states_from_specs(next_R, specs)
        assert following == expected
        transient.append(dict(boundary=i, source_count=len(current),
                              target_count=len(following), transitions=edges))
        current, R = following, next_R

    phases = []
    for minimum in (3, 4, 5, 6):
        i = Affine((minimum, 4, 0, 0))
        t = 4*i+8+Affine((0, 0, 4, 0))
        m = 4*t-3+Affine((0, 0, 0, 8))
        base = 2*m+1
        current = generic_states(minimum, i, t, m)
        expected = generic_states(minimum+1, i+1, 2*t, m)
        output = normalized(minimum, t, m)+normalized(minimum+1, 2*t, m)
        following, edges = step(cert, base, current, output)
        assert following == expected
        phases.append(dict(index_residue=minimum % 4,
                           affine_i=i.integers(), affine_t=t.integers(),
                           affine_m=m.integers(), source_count=len(current),
                           target_count=len(following), transitions=edges))

    m = Affine((77, 0, 0, 8))
    base = 2*m+1
    R = (3*m-1)/2
    for f in (0, 1):
        assert not list(cert.inverse(base, (1, 0, 0, f, R+f), R))
    return dict(coefficient_order=['constant', 'J', 'V', 'U'],
                variable_domain='J,V,U are arbitrary nonnegative integers',
                transient_domain='m=77+8U', transient_layers=transient,
                generic_phase_steps=phases,
                terminal_domain='m=77+8U; R=(3m-1)/2',
                terminal_first_row_edges=0, **cert.report())


def integer_inverse(base, state, output):
    """A separate integer implementation used only for bounded controls."""
    a, d, e, f, pending = state
    answer = set()
    for A, D, E, F in product((0, 1), repeat=4):
        numerator = output-pending-a-D-e+base*(A+d+E)
        if numerator % 2:
            continue
        x = numerator//2
        u, v = x+a-base*A, x+D-base*d
        low, high = u+v+e-base*E, u+v+F-base*f
        if 0 <= x <= 2*base-2 and all(0 <= v < base for v in (u, v, low, high)):
            answer.add((x, (A, D, E, F, high)))
    return answer


def integer_controls():
    records = []
    for nu in (5, 9, 13, 17, 33, 57, 105, 249):
        m = 5*2**(nu-1)-3
        base = 2*m+1
        R = [1]+[m+2-5*2**(i-1) if i % 2 else m-2+5*2**(i-1)
                 for i in range(1, nu)]+[0]
        target = [a+b for a, b in zip(R, R[1:])]
        current = set(product(ROOT_BITS, repeat=2))
        counts = []
        for i, symbol in enumerate(target, start=1):
            following = set()
            for q, z in current:
                for middle, Q in integer_inverse(base, q, symbol):
                    for outer, Z in integer_inverse(base, z, middle):
                        following.add((Q, Z))
            current = following
            counts.append(len(current))
            assert bool(current) == (i < nu)
            if 3 <= i < nu:
                symbolic = generic_states(i, Affine(i), Affine(5*2**(i-1)), Affine(m))
                expected = set(tuple(tuple(s[:4])+(int(s[4][0]),) for s in pair)
                               for pair in symbolic)
                assert current == expected
        records.append(dict(nu=nu, base=base, target_prefix=target,
                            product_state_counts=counts, first_empty_boundary=nu,
                            maximum_state_count=max(counts), full_root_enumerated=False))
    return records


def frozen_variant_controls():
    frozen = json.loads((ROOT/'results/compact_unbounded_critical_jumps.json').read_text())
    records = []
    for row in frozen['controls']:
        nu, m = row['nu'], row['half_base']
        C = row['intermediate_prefix']
        variants = [list(C), list(C), list(C)]
        variants[1][nu] -= m
        variants[2][nu] -= m
        variants[2][nu+1] -= m
        assert len({tuple(v) for v in variants}) == 3
        assert all(v[:nu] == C[:nu] for v in variants)
        R = [1]+[m+2-5*2**(i-1) if i % 2 else m-2+5*2**(i-1)
                 for i in range(1, nu)]+[0]
        assert C[:nu] == [a+b for a, b in zip(R, R[1:])]
        records.append(dict(nu=nu, base=row['base'], prefix_length=nu+2,
                            ending_variants=3, common_forbidden_prefix=C[:nu],
                            minimum_two_map_source_width=2*nu+2,
                            required_genuine_pair_width=2*nu))
    return records


def main():
    affine = affine_certificate()
    controls = integer_controls()
    variants = frozen_variant_controls()
    sources = (NOTE, SCRIPT, 'docs/compact-unbounded-critical-jumps.md',
               'results/compact_unbounded_critical_jumps.json',
               'docs/critical-prefix-two-predecessor-projection.md',
               'docs/critical-prefix-actual-two-step-attainment.md',
               'docs/compact-constructor-ancestry-obstruction.md')
    report = dict(status='passed', uniform_affine_certificate=affine,
                  bounded_raw_product_controls=controls,
                  frozen_three_variant_controls=variants,
                  theorem_scope=dict(raw_prefix_family='nu=1 mod4, nu>=5',
                      stationary_positive_corollary_family='nu=24r+9, r>=0',
                      all_second_predecessors_of_each_specified_prefix_excluded=True,
                      three_earliest_entry_variants_have_sharp_ancestry_ceiling_one=True,
                      arbitrary_other_jumps_or_intermediates_excluded=False,
                      ordinary_lychrel_claim_asserted=False),
                  source_sha256={p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources})
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='passed', affine_counts=affine['counts'],
                          generic_product_edges=sum(len(p['transitions']) for p in affine['generic_phase_steps']),
                          transient_product_edges=sum(len(p['transitions']) for p in affine['transient_layers']),
                          unique_sign_certificates=len(affine['unique_sign_certificates']),
                          bounded_bases=len(controls), frozen_three_variant_bases=len(variants)), indent=2))


if __name__ == '__main__':
    main()
