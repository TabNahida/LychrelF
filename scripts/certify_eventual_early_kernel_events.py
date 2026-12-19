"""Uniform affine certificates for eventual K3 early-event residue classes.

The sparse early-label theorem makes all-label coverage independent of m.
Each fixed residue class is certified on an unbounded integer half-line;
the integer controls are separate checks, not the source of that claim.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import q_step
from lychrelf.odd_kernel_early_labels import early_labels

HORIZON = 8
OUTPUT = ROOT/'results/eventual_early_kernel_events.json'


def add(*terms):
    return tuple(map(sum, zip(*terms)))


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def scale(a, k):
    return a[0]*k, a[1]*k


def at(a, q):
    return a[0]*q+a[1]


class Certificate:
    def __init__(self):
        self.minimum_q = 1
        self.inequalities = 0
        self.event_nonidentities = 0
        self.tight_constraints = []

    def nonnegative(self, a):
        """Certify a(q)>=0 on one exact integer half-line."""
        slope, constant = a
        assert slope >= 0, a
        assert slope or constant >= 0, a
        bound = max(1, -(constant//slope)) if slope else 1
        # -floor(constant/slope) equals ceil(-constant/slope).
        assert at(a, bound) >= 0, (a, bound)
        if bound > 1:
            assert at(a, bound-1) < 0
        self.inequalities += 1
        if bound > self.minimum_q:
            self.minimum_q = bound
            self.tight_constraints = [a]
        elif bound == self.minimum_q and bound > 1:
            self.tight_constraints.append(a)

    def digit(self, a, base):
        self.nonnegative(a)
        self.nonnegative(sub(add(base, (0,-1)), a))

    def identically_zero(self, a):
        """Return eventual equality and exclude any isolated integer root."""
        slope, constant = a
        if slope:
            bound = max(1, (-constant)//slope+1)
            self.minimum_q = max(self.minimum_q, bound)
            self.event_nonidentities += 1
            assert at(a, self.minimum_q) != 0
            return False
        return constant == 0


def divide(total, base, cert):
    """Euclidean quotient eventually becomes constant; certify the remainder."""
    assert base[0] > 0
    quotient, remainder_slope = divmod(total[0], base[0])
    if remainder_slope == 0 and total[1]-quotient*base[1] < 0:
        quotient -= 1
    digit = sub(total, scale(base, quotient))
    cert.digit(digit, base)
    return digit, quotient


def initial_word(label, base, cert):
    low, carry = divide(add(scale(label,2), (0,1)), base, cert)
    middle, high = divide(add(scale(label,2), (0,carry)), base, cert)
    word = (low,middle,(0,high))
    for digit in word:
        cert.digit(digit, base)
    assert high in (0,1)
    return word


def affine_add(word, carry, base, cert):
    result, carries = [], [carry]
    for left, right in zip(word, word[::-1]):
        digit, carry = divide(add(left,right,(0,carry)), base, cert)
        assert carry in (0,1)
        result.append(digit)
        carries.append(carry)
    return tuple(result), carry, tuple(carries)


def classify(residue, e, horizon):
    denominator, period = 2**horizon, 2**(horizon+1)
    k = ((3*denominator//2+e)*pow(residue,-1,period)) % period
    k = k or period
    assert (k*residue-denominator//2-e) % denominator == 0
    label = (2*k, (k*residue-denominator//2-e)//denominator)
    assert label[0] % 2 == 0 and label[1] % 2 == 1
    modulus, base = (period,residue), (2*period,2*residue+1)
    cert = Certificate()
    cert.nonnegative(add(label,(0,-1)))
    cert.nonnegative(sub(add(scale(modulus,2),(0,-1)), label))
    word = initial_word(label,base,cert)
    first_failure, first_head, first_two = None,None,None
    pattern = []
    for step in range(1,horizon+1):
        first, overflow, first_carries = affine_add(word,0,base,cert)
        if overflow:
            first_failure = step
            pattern.append({'step':step,'first_carries':first_carries})
            break
        second, top, second_carries = affine_add(first,1,base,cert)
        word = second+((0,top),)
        head_match = cert.identically_zero(sub(add(word[0],word[-1]),add(base,(0,-3))))
        if head_match:
            first_head = first_head or step
            if len(word) >= 4:
                second_match = cert.identically_zero(sub(add(word[1],word[-2]),add(base,(0,4))))
                if second_match:
                    first_two = first_two or step
        pattern.append({'step':step,'first_carries':first_carries,
                        'second_carries':second_carries,'digits':word})
    # Recheck every digit in the final state at the common certificate bound.
    b = at(base,cert.minimum_q)
    assert all(0 <= at(d,cert.minimum_q) < b for d in word)
    encoded = json.dumps(pattern,separators=(',',':')).encode()
    return {
        'e':e,'label_affine_in_q':label,'minimum_q':cert.minimum_q,
        'first_failure':first_failure,'first_head':first_head,
        'first_two_reference_pairs':first_two,
        'linear_nonnegative_checks':cert.inequalities,
        'event_nonidentity_checks':cert.event_nonidentities,
        'carry_and_digit_trace_sha256':sha256(encoded).hexdigest(),
    }


def literal_events(m,label,horizon):
    base = 2*m+1
    value,width = 2*label*(base+1)+1,3
    failure,head,two = None,None,None
    for step in range(1,horizon+1):
        result = q_step(value,width,base)
        if result is None:
            failure = step
            break
        value,width = result
        low,high = value % base, value//base**(width-1)
        if low+high == base-3:
            head = head or step
            if width >= 4:
                pair2 = value//base % base + value//base**(width-2) % base
                if pair2 == base+4:
                    two = two or step
    return failure,head,two


def main():
    horizon = HORIZON
    period = 2**(horizon+1)
    rows,controls,all_inequalities,all_events = [],0,0,0
    for residue in range(1,period,8):
        records = [classify(residue,e,horizon) for e in range(2**(horizon-2),2**horizon+1)]
        minimum_q = max(r['minimum_q'] for r in records)
        for q in (minimum_q,minimum_q+1,10**20+residue):
            m = period*q+residue
            labels = [at(r['label_affine_in_q'],q) for r in records]
            candidate_union = set(early_labels(2*m+1,horizon,'failure')) | set(early_labels(2*m+1,horizon,'head'))
            assert len(labels) == len(set(labels)) == 3*2**(horizon-2)+1
            assert set(labels) == candidate_union
            for r,label in zip(records,labels):
                expected = (r['first_failure'],r['first_head'],r['first_two_reference_pairs'])
                assert literal_events(m,label,horizon) == expected, (residue,q,label,expected)
                controls += 1
        all_inequalities += sum(r['linear_nonnegative_checks'] for r in records)
        all_events += sum(r['event_nonidentity_checks'] for r in records)
        rows.append({
            'm_residue':residue,'minimum_q':minimum_q,
            'minimum_m_in_this_tail':period*minimum_q+residue,
            'failure_counts_by_first_map':dict(sorted(Counter(r['first_failure'] for r in records if r['first_failure']).items())),
            'head_counts_by_first_time':dict(sorted(Counter(r['first_head'] for r in records if r['first_head']).items())),
            'two_reference_pair_acquisitions':sum(r['first_two_reference_pairs'] is not None for r in records),
            'records':records,
        })
    count_table = {}
    for row in rows:
        key = str(row['m_residue'] % 64)
        entry = {name:row[name] for name in ('failure_counts_by_first_map',
                 'head_counts_by_first_time','two_reference_pair_acquisitions')}
        assert count_table.setdefault(key,entry) == entry
    result = {
        'status':'eventual_early_kernel_events_certified',
        'horizon':horizon,'modulus_period':period,
        'modulus_restriction':'m=1 modulo 8; m=period*q+residue; integer q>=row.minimum_q',
        'residue_classes':len(rows),'candidate_trajectories_per_class':3*2**(horizon-2)+1,
        'symbolic_trajectories':sum(len(r['records']) for r in rows),
        'linear_nonnegative_checks':all_inequalities,
        'event_nonidentity_checks':all_events,
        'uniform_sufficient_q':max(r['minimum_q'] for r in rows),
        'uniform_sufficient_m':period*max(r['minimum_q'] for r in rows)+1,
        'event_counts_by_m_mod64':count_table,
        'independent_integer_trajectory_controls':controls,
        'all_labels_covered_by_sparse_candidate_theorem':True,
        'bounded_exception_region_classified':False,
        'stationary_root_existence_assumed':False,
        'full_return_horizon_exclusion_proved':False,
        'ordinary_Lychrel_existence_asserted':False,
        'rows':rows,
        'sources':{p:sha256((ROOT/p).read_bytes()).hexdigest() for p in (
            'scripts/certify_eventual_early_kernel_events.py',
            'lychrelf/odd_kernel_early_labels.py',
            'lychrelf/auxiliary_stationary_rays.py')},
    }
    OUTPUT.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('rows','sources')}))


if __name__ == '__main__':
    main()
