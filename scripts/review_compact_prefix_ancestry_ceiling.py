#!/usr/bin/env python3
"""Independent exact review of the compact-prefix ancestry ceiling.

No producer import. Affine expressions are represented by integer values at
0,e1,e2,e3; their coefficients are recovered exactly. All operations are
affine, and sign decisions prove bounds on entire nonnegative orthants.
The separate finite controls start from stationary-prefix state formulas.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = 'scripts/review_compact_prefix_ancestry_ceiling.py'
OUTPUT = 'results/compact_prefix_ancestry_ceiling_review.json'
PRODUCER_REPORT = 'results/compact_prefix_ancestry_ceiling.json'
BITS = tuple(product((0, 1), repeat=4))
ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


class Values(tuple):
    """Integer values of one affine expression at 0,e1,e2,e3."""
    def __new__(cls, value=0):
        values = (value,)*4 if isinstance(value, int) else tuple(value)
        assert len(values) == 4 and all(isinstance(x, int) for x in values)
        return tuple.__new__(cls, values)

    def __add__(self, other):
        return Values(a+b for a, b in zip(self, Values(other)))

    __radd__ = __add__

    def __neg__(self):
        return Values(-a for a in self)

    def __sub__(self, other):
        return self + -Values(other)

    def __rsub__(self, other):
        return Values(other) + -self

    def __mul__(self, scalar):
        return Values(a*scalar for a in self)

    __rmul__ = __mul__

    def half(self):
        assert all(a % 2 == 0 for a in self)
        return Values(a//2 for a in self)

    def coefficients(self):
        return (self[0],)+tuple(a-self[0] for a in self[1:])


def coefficients(value):
    return Values(value).coefficients()


class IndependentRelation:
    def __init__(self):
        self.counts = Counter()
        self.signs = set()

    def inverse(self, base, state, output):
        a, d, e, f, pending = state
        for A, D, E, F in BITS:
            self.counts['raw_carry_choices'] += 1
            numerator = output-pending-a-D-e+base*(A+d+E)
            c = coefficients(numerator)
            assert all(z % 2 == 0 for z in c[1:])
            if c[0] % 2:
                self.counts['fixed_odd_rejections'] += 1
                continue
            x = numerator.half()
            u, v = x+a-base*A, x+D-base*d
            low, high = u+v+e-base*E, u+v+F-base*f
            bounds = [x, 2*base-2-x]
            bounds += [z for digit in (u, v, low, high)
                       for z in (digit, base-1-digit)]
            vectors = [coefficients(z) for z in bounds]
            negatives = [z for z in vectors
                         if z[0] < 0 and all(t <= 0 for t in z[1:])]
            if negatives:
                self.counts['uniform_bound_rejections'] += 1
                self.signs.add((False, negatives[0]))
                continue
            assert all(all(t >= 0 for t in z) for z in vectors)
            self.signs.update((True, z) for z in vectors)
            self.counts['uniform_legal_raw_edges'] += 1
            assert low+pending == output
            yield x, (A, D, E, F, high)


def normalize(phase, t, m):
    return m+2-t if phase % 2 else m-2+t


def expand(normalized, specs):
    return {((a, d, e, f, normalized-e+f),
             (A, D, E, F, sigma-E+F))
            for a, d, e, A, D, sigma in specs
            for f, E, F in product((0, 1), repeat=3)}


def states(phase, i, t, m):
    residue = phase % 4
    if residue == 0:
        specs = [(1, 0, 0, 1, 0, m+t-i-2)]
    elif residue == 1:
        specs = [(0, 0, 1, 0, 0, (m-2*t+2*i+3).half())]
    elif residue == 2:
        specs = [(0, 1, d, 0, d, t-i-2+m*d) for d in (0, 1)]
    else:
        specs = [(1, 1, 0, 1, 1, (3*m-2*t+2*i+5).half())]
    return expand(normalize(phase, t, m), specs)


def serial(pair):
    return [list(q[:4])+[list(coefficients(q[4]))] for q in pair]


def key(record):
    return json.dumps(record, sort_keys=True, separators=(',', ':'))


def verify_step(relation, base, source, output, saved, expected):
    destination, edges = set(), []
    for q, z in source:
        for middle, Q in relation.inverse(base, q, output):
            for outer, Z in relation.inverse(base, z, middle):
                destination.add((Q, Z))
                edges.append(dict(source=serial((q, z)), target=serial((Q, Z)),
                                  middle_pair=list(coefficients(middle)),
                                  outer_pair=list(coefficients(outer))))
    assert destination == expected
    assert saved['source_count'] == len(source)
    assert saved['target_count'] == len(destination)
    # Compare the complete multiset, including every source and both input
    # pairs, not merely the target-state count or projected target language.
    assert Counter(map(key, edges)) == Counter(map(key, saved['transitions']))
    return destination


def replay_affine_certificate(certificate):
    relation = IndependentRelation()
    m = Values((77, 77, 77, 85))
    base = 2*m+1
    roots = [(0, 0, 1, f, Values(f)) for f in (0, 1)]
    current, normalized = set(product(roots, repeat=2)), Values(1)
    assert len(certificate['transient_layers']) == 3
    for i, saved in enumerate(certificate['transient_layers'], 1):
        assert saved['boundary'] == i
        next_normalized = normalize(i, 5*2**(i-1), m)
        if i == 1:
            specs = [(0, 0, d, 0, d, (m-5).half()+m*d) for d in (0, 1)]
        elif i == 2:
            specs = [(0, 1, 0, 0, 0, Values(6)),
                     (0, 1, 1, 0, 1, m+6), (0, 1, 1, 1, 0, Values(6))]
        else:
            specs = [(1, 1, 0, 1, 1, (3*m-29).half())]
        current = verify_step(relation, base, current,
                              normalized+next_normalized, saved,
                              expand(next_normalized, specs))
        normalized = next_normalized
    assert current == states(3, Values(3), Values(20), m)

    assert len(certificate['generic_phase_steps']) == 4
    for minimum, saved in zip((3, 4, 5, 6), certificate['generic_phase_steps']):
        i = Values((minimum, minimum+4, minimum, minimum))
        t = 4*i+8+Values((0, 0, 4, 0))
        m = 4*t-3+Values((0, 0, 0, 8))
        base = 2*m+1
        assert saved['index_residue'] == minimum % 4
        assert coefficients(i) == tuple(saved['affine_i'])
        assert coefficients(t) == tuple(saved['affine_t'])
        assert coefficients(m) == tuple(saved['affine_m'])
        verify_step(relation, base, states(minimum, i, t, m),
                    normalize(minimum, t, m)+normalize(minimum+1, 2*t, m),
                    saved, states(minimum+1, i+1, 2*t, m))

    m = Values((77, 77, 77, 85))
    base, normalized = 2*m+1, (3*m-1).half()
    for f in (0, 1):
        assert list(relation.inverse(base, (1, 0, 0, f, normalized+f), normalized)) == []
    assert dict(relation.counts) == certificate['counts']
    assert relation.signs == {
        (row['nonnegative'], tuple(row['coefficients']))
        for row in certificate['unique_sign_certificates']}
    assert certificate['terminal_first_row_edges'] == 0
    assert certificate['ambiguous_branch_count'] == 0
    return dict(
        representation='Integer affine basis values with exact recovered coefficients',
        raw_branch_counts=dict(sorted(relation.counts.items())),
        sign_certificate_count=len(relation.signs),
        transient_product_edges=sum(len(row['transitions'])
                                    for row in certificate['transient_layers']),
        generic_product_edges=sum(len(row['transitions'])
                                  for row in certificate['generic_phase_steps']),
        terminal_first_row_edges=0,
        complete_transition_multisets_match=True,
        all_signs_proved_over_unbounded_orthants=True)


def integer_inverse(base, state, output):
    """Separate scalar relation, without symbolic phase/state restrictions."""
    a, d, e, f, pending = state
    answer = set()
    for A, D, E, F in BITS:
        twice = output-pending-a-D-e+base*(A+d+E)
        if twice % 2:
            continue
        x = twice//2
        low, high = x+a-base*A, x+D-base*d
        lo, hi = low+high+e-base*E, low+high+F-base*f
        if 0 <= x <= 2*base-2 and all(0 <= z < base for z in (low, high, lo, hi)):
            assert lo+pending == output
            answer.add((x, (A, D, E, F, hi)))
    return answer


def independent_finite_control(nu):
    base = 5*2**nu-5
    m = base//2
    # Construct the stationary reference first, then subtract m at pair zero.
    # This independently identifies the claimed forbidden prefix P.
    reference = [(0, 0, 1)]
    for i in range(1, nu):
        reference.append((0, 1, base-5*2**(i-1)) if i % 2
                         else (1, 0, 5*2**(i-1)-1))
    reference.append((0, 0, m))
    normalized = [k+d-a for a, d, k in reference]
    target = [normalized[i]+normalized[i+1] for i in range(nu)]
    target[0] -= m
    current = set(product(ROOTS, repeat=2))
    counts, edges = [len(current)], 0
    for output in target:
        after = set()
        for first, second in current:
            for middle, Q in integer_inverse(base, second, output):
                for outer, Z in integer_inverse(base, first, middle):
                    after.add((Z, Q))
                    edges += 1
        current = after
        counts.append(len(current))
    assert counts[-1] == 0 and all(counts[:-1])
    return dict(nu=nu, base=base, forbidden_prefix=target,
                layer_state_counts_including_roots=counts,
                accepted_transition_records=edges, first_empty_prefix_length=nu)


def main():
    report = json.loads((ROOT/PRODUCER_REPORT).read_text())
    affine = replay_affine_certificate(report['uniform_affine_certificate'])
    finite = [independent_finite_control(nu) for nu in (9, 33, 57, 105, 249)]
    saved_controls = {row['nu']: row for row in report['bounded_raw_product_controls']}
    for row in finite:
        saved = saved_controls[row['nu']]
        assert row['base'] == saved['base']
        assert row['forbidden_prefix'] == saved['target_prefix']
        assert row['layer_state_counts_including_roots'][1:] == saved['product_state_counts']
    for name, digest in report['source_sha256'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest
    sources = (SCRIPT, 'docs/compact-prefix-ancestry-ceiling.md',
               'scripts/verify_compact_prefix_ancestry_ceiling.py', PRODUCER_REPORT)
    result = dict(
        status='passed', affine_certificate_review=affine,
        independent_finite_controls=finite,
        producer_source_hashes_checked=len(report['source_sha256']),
        source_sha256={name: sha256((ROOT/name).read_bytes()).hexdigest()
                       for name in sources},
        scope=dict(producer_imported=False, stationary_root_cycles_enumerated=False,
                   actual_two_map_exclusion_follows_from_necessary_relation=True,
                   claim_applies_to_three_specified_compact_prefixes=True,
                   arbitrary_critical_entries_or_lychrel_orbits_excluded=False))
    (ROOT/OUTPUT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='passed', affine=affine,
                          finite_nu=[row['nu'] for row in finite],
                          producer_source_hashes_checked=result['producer_source_hashes_checked']),
                     indent=2))


if __name__ == '__main__':
    main()
