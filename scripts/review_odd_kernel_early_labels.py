"""Independent bounded controls for the sparse K3 early-event theorem."""
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_kernel_early_labels import early_labels

NOTE = 'docs/odd-kernel-early-labels-review.md'
SCRIPT = 'scripts/review_odd_kernel_early_labels.py'
MODULE = 'lychrelf/odd_kernel_early_labels.py'
REPORT = 'results/odd_kernel_early_labels_review.json'


def digits(value, width, base):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return result


def reverse(value, width, base):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = result*base+digit
    assert value == 0
    return result


def Q(value, width, base):
    first = value+reverse(value, width, base)
    if first >= base**width:
        return None
    return first+reverse(first, width, base)+1


def literal_head_noise(value, width, base):
    ds = digits(value, width, base)
    carry = 0
    first_digits = []
    first_carries = [0]
    for j in range(width):
        carry, digit = divmod(ds[j]+ds[-1-j]+carry, base)
        first_digits.append(digit)
        first_carries.append(carry)
    if carry:
        return None
    carry = 1
    second_carries = [1]
    output_digits = []
    for j in range(width):
        carry, digit = divmod(first_digits[j]+first_digits[-1-j]+carry, base)
        second_carries.append(carry)
        output_digits.append(digit)
    output_digits.append(carry)
    source_head = ds[0]+ds[-1]
    image_head = output_digits[0]+output_digits[-1]
    epsilon, eta = first_carries[-2], second_carries[-2]
    m = (base-1)//2
    chi = int(source_head == m and epsilon == eta == 0)
    noise = 1+epsilon-chi
    assert noise in (0, 1, 2)
    assert image_head == 2*source_head+epsilon+1-2*m*(source_head >= m)-chi
    assert 0 <= image_head <= 2*m+1
    return noise


def legal_label(residue, m):
    return residue if residue % 2 else residue+m


def formula_labels(m, horizon, event):
    if horizon == 1 and (event == 'failure' or m >= 3):
        return set()
    if m == 1:
        return {1}
    if event == 'failure' and horizon == 2:
        return {2*m-1}
    t = horizon-1 if event == 'failure' else horizon
    lower = 2**(t-2)+(event == 'head')
    upper = 2**t-(event == 'failure')
    inv2, invpower = pow(2, -1, m), pow(2**t, -1, m)
    return {legal_label((-inv2-invpower*e) % m, m)
            for e in range(lower, upper+1)}


def candidate_controls():
    cases = 0
    for m in list(range(1, 258, 2))+[513, 1753, 8*10**30+1]:
        for event in ('failure', 'head'):
            previous = set()
            for horizon in range(1, 13):
                expected = formula_labels(m, horizon, event)
                actual = early_labels(2*m+1, horizon, event)
                labels = list(actual)
                assert len(labels) == len(set(labels)) == actual.count
                assert set(labels) == expected
                assert all(1 <= t <= 2*m-1 and t % 2 for t in labels)
                assert previous <= expected
                previous = expected
                cases += 1
    for event in ('failure', 'head'):
        candidates = early_labels(147, 10**100, event)
        assert candidates.count == 73
        assert set(candidates) == set(range(1, 146, 2))
    return dict(odd_m_inclusive=[1, 257], extra_m=[513, 1753, 8*10**30+1],
                horizons_inclusive=[1, 12], exact_set_comparisons=cases,
                huge_horizon=10**100, huge_horizon_checks=2)


def complete_kernel_controls():
    kernels = defined_maps = failures = head_events = first_noises = 0
    failure_examples = []
    for m in range(1, 258, 2):
        base = 2*m+1
        failures_by = {h: set() for h in range(1, 13)}
        heads_by = {h: set() for h in range(1, 13)}
        for label in range(1, 2*m, 2):
            kernels += 1
            value, width = 2*label*(base+1)+1, 3
            r = label % m
            assert sum(digits(value, width, base)[::2]) == 2*r+1
            for step in range(1, 13):
                image = Q(value, width, base)
                noise = literal_head_noise(value, width, base)
                if image is None:
                    assert noise is None and step >= 2
                    failures += 1
                    for h in range(step, 13):
                        failures_by[h].add(label)
                    if len(failure_examples) < 8:
                        failure_examples.append(dict(m=m, label=label, first_failure=step))
                    break
                defined_maps += 1
                assert noise is not None
                if step == 1 and m >= 3:
                    assert noise in (1, 2)
                    first_noises += 1
                value, width = image, width+1
                head = value % base+value//base**(width-1)
                if step == 1 and m >= 3:
                    expected = (4*r+3 if r <= (m-3)//2 else
                                1 if r == (m-1)//2 else 4*r+4-2*m)
                    assert head == expected != 2*m-2
                if head == 2*m-2:
                    head_events += 1
                    for h in range(step, 13):
                        heads_by[h].add(label)

        for h in range(1, 13):
            assert failures_by[h] <= formula_labels(m, h, 'failure')
            assert heads_by[h] <= formula_labels(m, h, 'head')
    # A candidate need not be an actual failure; later noise can be zero.
    small_m = 5
    endpoint = 2*(2*small_m-1)*(2*small_m+2)+1
    first = Q(endpoint, 3, 2*small_m+1)
    assert Q(first, 4, 2*small_m+1) is not None
    assert Q(1, 3, 7) == 101 and Q(101, 4, 7) == 2289
    assert literal_head_noise(101, 4, 7) == 0
    # Nonvacuous head control, evaluated by integer digit extraction.
    sentinel_first = Q(2*3*36+1, 3, 35)
    sentinel_second = Q(sentinel_first, 4, 35)
    assert sentinel_second % 35+sentinel_second//35**4 == 32
    assert head_events > 0
    return dict(odd_m_inclusive=[1, 257], horizon=12, kernels=kernels,
                defined_maps=defined_maps, first_failure_events=failures,
                head_occurrences=head_events, initial_nonzero_noises=first_noises,
                failure_examples=failure_examples,
                insufficiency_example=dict(m=5, label=9, map2_defined=True),
                positive_head_sentinel=dict(m=17, label=3, step=2, head=32),
                later_zero_noise_example=dict(base=7, source=1, first=101, second=2289))


def fixed_residue_controls():
    small = [m for m in range(3, 1026, 2) if gcd(m, 3) == 1]
    large = [8*10**k+1 for k in (10, 20, 30, 60)]
    large = [m if gcd(m, 3) == 1 else m+8 for m in large]
    traces = defined_maps = failure_bound_checks = head_bound_checks = 0
    for m in small+large:
        base = 2*m+1
        label = legal_label(-pow(3, -1, m) % m, m)
        assert (3*label+1) % m == 0
        assert label == ((2*m-1)//3 if m % 3 == 2 else (4*m-1)//3)
        value, width = 2*label*(base+1)+1, 3
        first_failure = None
        acquired = set()
        horizon = 32 if m in large else 16
        for step in range(1, horizon+1):
            image = Q(value, width, base)
            if image is None:
                first_failure = step
                break
            defined_maps += 1
            value, width = image, width+1
            if value % base+value//base**(width-1) == 2*m-2:
                acquired.add(step)
        assert first_failure is None or first_failure > 2
        for h in range(3, horizon+1):
            if m > 7*2**(h-2)-3:
                assert first_failure is None or first_failure > h
                failure_bound_checks += 1
        for h in range(2, horizon+1):
            if m > 7*2**(h-1):
                assert not {t for t in acquired if t <= h}
                head_bound_checks += 1
        traces += 1
    return dict(small_odd_m_inclusive=[3, 1025], restriction='gcd(3,m)=1',
                small_horizon=16, large_m=large, large_horizon=32,
                fixed_label_traces=traces, defined_maps=defined_maps,
                failure_inequality_checks=failure_bound_checks,
                head_inequality_checks=head_bound_checks,
                stationary_root_existence_assumed=False)


def main():
    report = dict(status='passed', candidate_sets=candidate_controls(),
                  complete_small_kernels=complete_kernel_controls(),
                  fixed_residue=fixed_residue_controls(),
                  full_symbolic_parameter_partition_replayed=False,
                  stationary_root_census_replayed=False,
                  universal_return_cycle_exclusion_asserted=False,
                  source_sha256={name: sha256((ROOT/name).read_bytes()).hexdigest()
                                 for name in (NOTE, SCRIPT, MODULE)})
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
