#!/usr/bin/env python3
"""Independent, read-only audit of the eventual eight-map affine certificate.

The producer is not imported or run. Quotients are chosen by exact evaluation
at a fixed probe, then proved on the saved half-lines by affine inequalities.
The probe is therefore not an extrapolation assumption. Event-root exclusion,
every minimal certified threshold, every trace hash, and literal event labels
are checked separately. Only this review's report is written.
"""
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT/'results/eventual_early_kernel_events.json'
OUTPUT = ROOT/'results/eventual_early_kernel_events_review.json'
PROBE = 10**9


def value(poly, q):
    return poly[0]*q+poly[1]


def plus(x, y, extra=0):
    return x[0]+y[0], x[1]+y[1]+extra


def minus(x, y):
    return x[0]-y[0], x[1]-y[1]


class Audit:
    def __init__(self, base, certified_q):
        self.base, self.certified_q = base, certified_q
        self.lower_bounds = []
        self.event_root_bounds = []
        self.inequalities = 0
        self.event_nonidentities = 0
        self.divisions = 0
        self.integer_limit_negative_remainders = 0
        self.negative_event_slopes = 0

    def nonnegative(self, poly):
        a, c = poly
        assert a >= 0 and (a > 0 or c >= 0)
        bound = max(1, (-c+a-1)//a) if a else 1
        assert value(poly, self.certified_q) >= 0
        assert value(poly, bound) >= 0
        assert bound == 1 or value(poly, bound-1) < 0
        self.lower_bounds.append((bound, poly))
        self.inequalities += 1

    def divide(self, total):
        # Select without using the producer's limiting-quotient rule.
        h = value(total, PROBE)//value(self.base, PROBE)
        rem = (total[0]-h*self.base[0], total[1]-h*self.base[1])
        self.nonnegative(rem)
        self.nonnegative((self.base[0]-rem[0], self.base[1]-1-rem[1]))
        # Audit that separate limiting rule too, including the one-sided
        # approach to an integer limit from below.
        limit_floor, slope_remainder = divmod(total[0], self.base[0])
        correction = int(slope_remainder == 0 and total[1]-limit_floor*self.base[1] < 0)
        assert h == limit_floor-correction
        self.integer_limit_negative_remainders += correction
        self.divisions += 1
        return rem, h

    def equal_zero(self, poly):
        a, c = poly
        if not a:
            return c == 0
        root = Fraction(-c, a)
        bound = max(1, root.numerator//root.denominator+1)
        assert Fraction(bound) > root
        assert self.certified_q >= bound
        assert value(poly, self.certified_q) != 0
        self.event_root_bounds.append((bound, poly, [root.numerator, root.denominator]))
        self.event_nonidentities += 1
        self.negative_event_slopes += a < 0
        return False

    def reverse_add(self, word, incoming):
        out, carries = [], [incoming]
        carry = incoming
        for i, digit in enumerate(word):
            remainder, carry = self.divide(plus(digit, word[-1-i], carry))
            assert carry in (0, 1)
            out.append(remainder)
            carries.append(carry)
        return out, carries


def reverse_integer(n, width, base):
    out = 0
    for _ in range(width):
        n, d = divmod(n, base)
        out = out*base+d
    assert n == 0
    return out


def literal_events(m, label):
    b, w = 2*m+1, 3
    n, head, two, failure = 2*label*(b+1)+1, None, None, None
    for step in range(1, 9):
        z = n+reverse_integer(n, w, b)
        if z >= b**w:
            failure = step
            break
        n = z+reverse_integer(z, w, b)+1
        w += 1
        if n % b+n//b**(w-1) == b-3:
            head = head or step
            if (n//b) % b+(n//b**(w-2)) % b == b+4:
                two = two or step
    return failure, head, two


def candidate_review(residue, record):
    e, q0 = record['e'], record['minimum_q']
    # Solve the odd-label congruence by direct finite search; no producer
    # inverse helper or candidate API is used.
    ks = [k for k in range(1, 513) if (k*residue-384-e) % 512 == 0]
    assert len(ks) == 1
    k = ks[0]
    constant, remainder = divmod(k*residue-128-e, 256)
    assert remainder == 0 and constant % 2 == 1
    label = (2*k, constant)
    assert list(label) == record['label_affine_in_q']
    base, modulus = (1024, 2*residue+1), (512, residue)
    check = Audit(base, q0)
    check.nonnegative((label[0], label[1]-1))
    check.nonnegative((2*modulus[0]-label[0], 2*modulus[1]-1-label[1]))
    low, carry = check.divide((2*label[0], 2*label[1]+1))
    middle, high = check.divide((2*label[0], 2*label[1]+carry))
    word = [low, middle, (0, high)]
    assert high in (0, 1)
    for d in word:
        check.nonnegative(d)
        check.nonnegative((base[0]-d[0], base[1]-1-d[1]))
    # Exact polynomial identity: degree at most three, so four distinct
    # evaluations prove normalization preserves 2*T*(B+1)+1.
    for q in (0, 1, 2, 3):
        B, T = value(base, q), value(label, q)
        assert sum(value(d, q)*B**i for i, d in enumerate(word)) == 2*T*(B+1)+1
    trace, failure, head, two = [], None, None, None
    for step in range(1, 9):
        first, first_carries = check.reverse_add(word, 0)
        if first_carries[-1]:
            failure = step
            trace.append({'step': step, 'first_carries': first_carries})
            break
        second, second_carries = check.reverse_add(first, 1)
        word = second+[(0, second_carries[-1])]
        head_target = (base[0], base[1]-3)
        if check.equal_zero(minus(plus(word[0], word[-1]), head_target)):
            head = head or step
            pair_target = (base[0], base[1]+4)
            if check.equal_zero(minus(plus(word[1], word[-2]), pair_target)):
                two = two or step
        trace.append({'step': step, 'first_carries': first_carries,
                      'second_carries': second_carries, 'digits': word})
    assert [failure, head, two] == [record[key] for key in
                                    ('first_failure', 'first_head', 'first_two_reference_pairs')]
    trace_hash = hashlib.sha256(json.dumps(trace, separators=(',', ':')).encode()).hexdigest()
    assert trace_hash == record['carry_and_digit_trace_sha256']
    min_ineq = max(bound for bound, _ in check.lower_bounds)
    min_event = max([1]+[bound for bound, *_ in check.event_root_bounds])
    assert max(min_ineq, min_event) == q0
    assert check.inequalities == record['linear_nonnegative_checks']
    assert check.event_nonidentities == record['event_nonidentity_checks']
    # The exact recorded per-candidate boundary is generally below its
    # residue class's common bound; this is a different literal control.
    m, T = value(modulus, q0), value(label, q0)
    assert 1 <= T <= 2*m-1 and T % 2 == 1
    assert (256*T+128+e) == k*m
    assert literal_events(m, T) == (failure, head, two)
    tight = {'m_residue': residue, 'e': e, 'minimum_q': q0,
             'inequality_threshold': min_ineq, 'event_root_threshold': min_event,
             'tight_inequalities': [p for bound, p in check.lower_bounds if bound == q0 and q0 > 1],
             'tight_event_roots': [{'difference': p, 'root': root}
                                   for bound, p, root in check.event_root_bounds if bound == q0 and q0 > 1]}
    return check, tight


def main():
    data = json.loads(CERT.read_text())
    assert data['horizon'] == 8 and data['modulus_period'] == 512
    assert [r['m_residue'] for r in data['rows']] == list(range(1, 512, 8))
    totals = Counter()
    threshold_reasons, threshold_hist, count_table = [], Counter(), {}
    for row in data['rows']:
        r = row['m_residue']
        assert [x['e'] for x in row['records']] == list(range(64, 257))
        qrow = 1
        counts = {name: Counter() for name in ('failure', 'head')}
        for rec in row['records']:
            check, tight = candidate_review(r, rec)
            qrow = max(qrow, rec['minimum_q'])
            threshold_hist[rec['minimum_q']] += 1
            totals['symbolic_trajectories'] += 1
            totals['linear_inequalities'] += check.inequalities
            totals['event_nonidentities'] += check.event_nonidentities
            totals['divisions'] += check.divisions
            totals['integer_limit_negative_remainders'] += check.integer_limit_negative_remainders
            totals['negative_slope_event_comparisons'] += check.negative_event_slopes
            if rec['minimum_q'] == data['uniform_sufficient_q']:
                threshold_reasons.append(tight)
            for kind in counts:
                if rec['first_'+kind]:
                    counts[kind][str(rec['first_'+kind])] += 1
            assert rec['first_two_reference_pairs'] is None
        assert qrow == row['minimum_q']
        assert row['minimum_m_in_this_tail'] == 512*qrow+r
        assert dict(counts['failure']) == row['failure_counts_by_first_map']
        assert dict(counts['head']) == row['head_counts_by_first_time']
        expected = {'failure_counts_by_first_map': dict(counts['failure']),
                    'head_counts_by_first_time': dict(counts['head']),
                    'two_reference_pair_acquisitions': 0}
        key = str(r % 64)
        assert count_table.setdefault(key, expected) == expected
    assert totals['symbolic_trajectories'] == data['symbolic_trajectories'] == 12352
    assert totals['linear_inequalities'] == data['linear_nonnegative_checks'] == 2696128
    assert totals['event_nonidentities'] == data['event_nonidentity_checks'] == 89632
    assert count_table == data['event_counts_by_m_mod64']
    assert max(threshold_hist) == data['uniform_sufficient_q'] == 81
    assert 512*81+1 == data['uniform_sufficient_m'] == 41473

    # Complete all-label controls, one of each count class, immediately at
    # the uniform sufficient m threshold. Labels outside the candidate union
    # are included. This finite check is separate from the sparse-label proof.
    complete_controls = []
    for m in range(41473, 41530, 8):
        r, q = m % 512, m//512
        row = next(row for row in data['rows'] if row['m_residue'] == r)
        assert q >= row['minimum_q']
        candidates = {value(rec['label_affine_in_q'], q):
                      (rec['first_failure'], rec['first_head'], rec['first_two_reference_pairs'])
                      for rec in row['records']}
        assert len(candidates) == 193
        failure, head = Counter(), Counter()
        for label in range(1, 2*m, 2):
            actual = literal_events(m, label)
            assert actual == candidates.get(label, (None, None, None)), (m, label, actual)
            if actual[0]: failure[actual[0]] += 1
            if actual[1]: head[actual[1]] += 1
        complete_controls.append({'m': m, 'base': 2*m+1, 'all_legal_odd_labels': m,
                                  'candidate_labels': 193,
                                  'outside_candidate_labels_checked': m-193,
                                  'failure_counts_by_first_map': dict(failure),
                                  'head_counts_by_first_time': dict(head)})
    sources = [Path(__file__), CERT, ROOT/'scripts/certify_eventual_early_kernel_events.py',
               ROOT/'docs/eventual-early-kernel-events.md',
               ROOT/'docs/eventual-early-kernel-events-review.md',
               ROOT/'docs/odd-kernel-early-labels-review.md',
               ROOT/'lychrelf/odd_kernel_early_labels.py']
    assert all(hashlib.sha256((ROOT/p).read_bytes()).hexdigest() == h for p, h in data['sources'].items())
    report = {'schema': 'eventual-early-kernel-events-independent-review-v1',
              'status': 'passed', 'producer_imported_or_run': False,
              'quotient_selection': 'exact evaluation at q=10^9, then certified affine residual bounds on the whole half-line',
              'finite_probe_used_as_unbounded_proof': False,
              'totals': dict(totals),
              'per_candidate_integer_boundary_controls': totals['symbolic_trajectories'],
              'all_saved_trace_hashes_match': True,
              'all_saved_candidate_thresholds_match': True,
              'minimum_q_histogram': dict(sorted(threshold_hist.items())),
              'maximal_threshold_reasons': threshold_reasons,
              'period_512_odd_label_formulas_verified': True,
              'period_64_count_table_all_eight_lifts_checked': count_table,
              'uniform_sufficient_q': 81, 'uniform_sufficient_m': 41473,
              'uniform_threshold_optimality_asserted': False,
              'complete_all_label_controls': complete_controls,
              'complete_all_label_control_count': sum(r['all_legal_odd_labels'] for r in complete_controls),
              'complete_outside_candidate_control_count': sum(r['outside_candidate_labels_checked'] for r in complete_controls),
              'all_label_unbounded_coverage_relies_on_imported_sparse_label_theorem': True,
              'bounded_exception_region_classified': False,
              'stationary_root_existence_assumed': False,
              'full_return_horizon_exclusion_proved': False,
              'sources': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in sources}}
    OUTPUT.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'report': str(OUTPUT.relative_to(ROOT)), 'status': 'passed',
                      'totals': dict(totals), 'complete_all_label_controls': report['complete_all_label_control_count'],
                      'outside_candidate_controls': report['complete_outside_candidate_control_count'],
                      'maximal_threshold_candidates': len(threshold_reasons)}, indent=2))


if __name__ == '__main__':
    main()
