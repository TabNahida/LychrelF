"""Independent bounded controls for the center-return arithmetic review."""
from collections import Counter
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
NOTE = 'docs/odd-center-return-arithmetic-review.md'
SCRIPT = 'scripts/review_odd_center_return_arithmetic.py'
REPORT = 'results/odd_center_return_arithmetic_review.json'
AUTHOR_FILES = ('docs/odd-center-return-arithmetic.md',
                'lychrelf/odd_center_return_sieve.py',
                'tests/test_odd_center_return_sieve.py')
sys.path.insert(0, str(ROOT))


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def phi(n):
    return sum(gcd(k, n) == 1 for k in range(1, n+1))


def order(a, n):
    if n == 1:
        return 1
    assert gcd(a, n) == 1
    value, steps = a % n, 1
    while value != 1:
        value = value*a % n
        steps += 1
    return steps


def reverse(value, width, base):
    answer = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        answer = answer*base+digit
    assert value == 0
    return answer


def arithmetic_controls():
    parameter_pairs = total_orbits = total_labels = 0
    for m in range(1, 502, 2):
        if gcd(3, m) != 1:
            continue
        labels = list(range(1, 2*m, 2))
        assert len({T % m for T in labels}) == m
        for L in range(1, 17):
            a = pow(4, 2*L, m)
            inv3 = pow(3, -1, m)
            targets = {(a*T+(a-1)*inv3) % m for T in labels}
            assert len(targets) == m
            remaining = set(range(m))
            observed = []
            while remaining:
                start = min(remaining)
                orbit, z = [], start
                while z not in orbit:
                    orbit.append(z)
                    remaining.remove(z)
                    z = a*z % m
                assert z == start
                d = m//gcd(start, m)
                expected = order(a, d)
                assert len(orbit) == expected
                assert expected == order(2, d)//gcd(order(2, d), 4*L)
                observed.append(len(orbit))
            assert len(observed) == sum(phi(d)//order(a, d) for d in divisors(m))
            assert max(observed) == order(a, m)
            assert sum(length == 1 for length in observed) == gcd(a-1, m)
            parameter_pairs += 1
            total_orbits += len(observed)
            total_labels += m
        if m >= 3:
            fibers = Counter((2*(3*T+1)) % m for T in labels)
            fibers.update((3*W+2) % m for W in range(1, 2*m-2, 2))
            assert fibers[(m-1) % m] == 1
            assert all(count == (1 if z == m-1 else 2) for z, count in fibers.items())
    return dict(m_odd_inclusive=[1, 501], additional_restriction='gcd(m,3)=1',
                L_inclusive=[1, 16], parameter_pairs=parameter_pairs,
                permutation_labels=total_labels, permutation_orbits=total_orbits,
                divisor_order_formula_verified=True, D5_fibers_verified=True)


def literal_controls():
    defined = undefined = 0
    for m in (1, 3, 5, 7, 9):
        base = 2*m+1
        for width in range(1, 4):
            for x in range(base**width):
                first = x+reverse(x, width, base)
                if first >= base**width:
                    undefined += 1
                    continue
                value = first+reverse(first, width, base)+1
                assert value < base**(width+1)
                assert (value-4*x-1) % (2*m) == 0
                source = pow(4, -width, m)*(3*x+1) % m
                target = pow(4, -width-1, m)*(3*value+1) % m
                assert source == target
                defined += 1
        if gcd(m, 3) == 1 and m >= 3:
            for T in range(1, 2*m, 2):
                K3 = 2*T*(base+1)+1
                assert 32*pow(4, -3, m)*(3*K3+1) % m == 2*(3*T+1) % m
            for W in range(1, 2*m-2, 2):
                delta = int(W > m)
                K4 = 2*W*(base+1)**2+(2-delta)*base**2+3+delta
                assert 32*pow(4, -4, m)*(3*K4+1) % m == (3*W+2) % m
    return dict(m_values=[1, 3, 5, 7, 9], width_inclusive=[1, 3],
                enumeration='all integers at each retained width',
                defined_Q_steps=defined, undefined_Q_steps=undefined,
                invariant_verified=True, kernel_normalizations_verified=True)


def implementation_controls():
    from lychrelf.odd_center_return_sieve import (
        arithmetic_cycles, forced_target, path_bound, uncovered_cycles,
    )
    targets_checked = deletion_subsets = 0
    for m in range(5, 102, 2):
        if gcd(3, m) != 1:
            continue
        base = 2*m+1
        labels = list(range(1, 2*m, 2))
        reverse_labels = {(4*T+1) % m: T for T in labels}
        for L in range(3, 11):
            expected = {}
            for T in labels:
                value = (4*T+1) % m
                for _ in range(2*L):
                    value = (4*value+1) % m
                expected[T] = reverse_labels[value]
                assert forced_target(base, L, T) == expected[T]
                targets_checked += 1
            cycles = arithmetic_cycles(base, L)
            assert sorted(T for cycle in cycles for T in cycle) == labels
            for cycle in cycles:
                assert all(expected[T] == cycle[(i+1) % len(cycle)]
                           for i, T in enumerate(cycle))
            if m not in (5, 7, 11) or L > 6:
                continue
            for mask in range(1 << m):
                absent = {T for i, T in enumerate(labels) if mask & (1 << i)}
                longest = 0
                for start in labels:
                    seen, T = set(), start
                    while T not in absent and T not in seen:
                        seen.add(T)
                        T = expected[T]
                    if T in seen:
                        longest = None
                        break
                    longest = max(longest, len(seen))
                assert path_bound(base, L, absent) == longest
                assert bool(uncovered_cycles(base, L, absent)) == (longest is None)
                deletion_subsets += 1
    return dict(author_targets_checked=targets_checked,
                direct_reference='iterate x -> 4*x+1 for 2L steps, then decode q_T residue',
                exhaustive_edge_deletion_subsets=deletion_subsets,
                deletion_reference='literal directed walks until an absent edge or repeated vertex',
                implementation_passed=True)


def main():
    report = dict(status='passed', scope='arithmetic controls, not actual graph acyclicity',
                  permutation_checks=arithmetic_controls(),
                  literal_checks=literal_controls(),
                  implementation_checks=implementation_controls(),
                  source_sha256={name: sha256((ROOT/name).read_bytes()).hexdigest()
                                 for name in (NOTE, SCRIPT)+AUTHOR_FILES})
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
