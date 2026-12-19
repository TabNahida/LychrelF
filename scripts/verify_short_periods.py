#!/usr/bin/env python3
"""Check case coverage, recover shortest labels and prove every short-period witness."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "results/short_periods.json"
REPORT = ROOT / "results/short_periods_audit.json"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def expected():
    # At periods 4 and 5, gcd(g, 2^p-1)=1 and 2^p-1 is squarefree.
    # A reduced denominator m is possible exactly when m*m divides b-1.
    for p, divisors, limit in ((4, (3, 5, 15), 5000), (5, (31,), 2000000),
                               (6, (), 200)):
        if p == 6:
            bases = range(4, 201)
        else:
            bases = sorted({b for m in divisors for b in range(1+m*m, limit+1, m*m)})
        for b in bases:
            for bits in product((0, 1), repeat=p):
                g = sum(bits)
                if not 0 < g <= (4 if b == 4 and p == 6 else p//2):
                    continue
                if g*b.bit_length() < p:
                    continue
                if any(bits[::-1] < (bits[i:]+bits[:i])[::-1] for i in range(p)):
                    continue
                if p < 6:
                    ds = sorted(j*((b-1)//m) for m in divisors if (b-1)%(m*m) == 0
                                for j in range(1, m) if gcd(j, m) == 1)
                else:
                    ds = [d for d in range(1, b-1) if 63*d % (b-1) == 0
                          and g*d % gcd(63, b-1) == 0]
                if ds:
                    yield (b, "".join(map(str, bits))), ds


def bulk(b, bits, d):
    result = []
    for bit in bits:
        c = int(2*d >= b)
        d = 2*d % (b-1)
        result.append((c, d-c if bit else c))
    return tuple(result)


def examples(b, pattern, distances):
    """Solve for the whole first pair sum, using a congruence and literal range checks."""
    bits = tuple(map(int, pattern))
    det = 2**bits.count(0)-1
    # 0 <= q0 <= 2b-2. Both possible representatives modulo b matter.
    shifts = [[] for _ in range(det)]
    for j in range(2*det):
        shifts[(-j*b)%det].append(j*b)
    choices = list(product((0, 1), repeat=len(bits)))
    targets = {bulk(b, bits, d): d for d in distances}
    nodes, parents = [()], {(): None}
    result = []
    for state in nodes:
        if state in targets:
            path = []
            v = state
            while v:
                v, lo, hi = parents[v]
                path.append((lo, hi))
            d = targets[state]
            check(len(path) == distances[d], "independent distance")
            result.append(witness(b, bits, d, path[::-1]))
            if len(result) == len(targets):
                return sorted(result, key=lambda item: item["digit"])
        current = state or ((0, 0),)*len(bits)
        for guess in choices:
            if not state and any(bit and not h for bit, h in zip(bits, guess)):
                continue
            offset = 0
            for bit, (c, z), f in zip(bits, current, guess):
                offset = offset+c+z+f if bit else 2*offset+c+f
            r = -offset % b
            for shift in shifts[r%det]:
                q0 = (r+shift)//det
                y = current[-1][1]+guess[-1]
                if not 0 <= q0-y < b:
                    continue
                q = q0
                cut, low, high = [], [], []
                for bit, (c, val), h in zip(bits, current, guess):
                    C, x = divmod(q+c, b)
                    if bit:
                        z, y = q-b*h, val+h
                        if not -1 <= z < b:
                            break
                    else:
                        z, y = h, q+h-b*val
                    if not int(not state) <= y < b:
                        break
                    cut.append((C, z))
                    q = x+y
                    low.append(x)
                    high.append(y)
                else:
                    v = tuple(cut)
                    if q == q0 and v not in parents:
                        parents[v] = (state, low[-1:]+low[:-1], high[-1:]+high[:-1])
                        nodes.append(v)
    raise ValueError(("missing witness", b, pattern))


def check_seed(b, bits, d, seed):
    """Derive both interpolation orbits from the initial word alone."""
    powers = {}

    def value(digits):
        if len(digits) > 64:
            j = len(digits)//2
            if j not in powers:
                powers[j] = b**j
            return value(digits[:-j])*powers[j]+value(digits[-j:])
        n = 0
        for x in digits:
            n = b*n+x
        return n

    def add(word):
        n = value(word)+value(word[::-1])
        result = []
        if len(word) > 512:
            # A digit candidate avoids long chains of big-integer divisions.
            # Verify it against the integer sum with a balanced evaluation.
            carry = 0
            for u, v in zip(word, reversed(word)):
                carry, x = divmod(u+v+carry, b)
                result.append(x)
            if carry:
                result.append(carry)
            check(value(result[::-1]) == n, "integer addition")
            return result[::-1]
        while n:
            n, digit = divmod(n, b)
            result.append(digit)
        return result[::-1]

    w = len(seed)//2
    check(type(b) is int and b >= 2 and type(d) is int and 0 < d < b-1, "parameters")
    check(w and bits and all(bit in (0, 1) for bit in bits) and sum(bits), "growth")
    check(len(seed) == 2*w and all(type(x) is int and 0 <= x < b for x in seed), "seed")
    def insert(k):
        return seed[:w]+[d]*k+seed[w:]
    a, a1 = insert(0), insert(1)
    mismatches = []
    for i in range(len(bits)):
        e = 2**i*d % (b-1)
        check(len(a) == 2*w+sum(bits[:i]) and a[0], "schedule")
        check(a[w:len(a)-w] == [e]*sum(bits[:i]), "middle")
        check(a1 == a[:w]+[e]+a[w:], "interpolation")
        j = next((j for j in range(w) if a[j] != a[-j-1]), None)
        check(j is not None, "palindrome")
        mismatches.append(j)
        a, a1 = add(a), add(a1)
    check(a == insert(sum(bits)) and a1 == insert(1+sum(bits)), "return")
    return mismatches


def witness(b, bits, d, path):
    seed = [y[0] for x, y in path]+[x[0] for x, y in reversed(path)]
    return dict(base=b, schedule="".join(map(str, bits)), digit=d, width=len(path),
                mismatch_depths=check_seed(b, bits, d, seed), seed=seed)


def smaller_period_check():
    """Only extra case for minimality at the two period-five bases."""
    b = 1634662
    nodes, records = [()], []
    for state in nodes:
        c, h = zip(*(state or [(0, 0)]*4))
        for bits in product((0, 1), repeat=8):
            C, H = bits[:4], bits[4:]
            if not state and not H[3]:
                continue
            # The fourth trial high bit is the current, deferred one.
            v = 0
            for i in range(3):
                v = 2*v+c[i]+H[i]-b*(C[i]+h[i])
            v += c[3]+h[3]+H[3]-b*C[3]
            q, remainder = divmod(-v, 7)
            if remainder:
                continue
            initial = q
            for i in range(3):
                x, y = q+c[i]-b*C[i], q+H[i]-b*h[i]
                if not (0 <= x < b and int(not state) <= y < b):
                    break
                q = x+y
            else:
                z = q-b*H[3]
                x, y = q+c[3]-b*C[3], h[3]+H[3]
                if not (-1 <= z < b and 0 <= x < b and 0 <= y < b and x+y == initial):
                    continue
                cut = tuple(zip(C, H[:3]+(z,)))
                records.append(dict(source=state, target=cut, first_sum=initial))
                if cut not in nodes:
                    nodes.append(cut)
    check(len(nodes) == 3 and len(records) == 2, "supplementary search")
    for d in (544887, 1089774):
        check(bulk(b, (0, 0, 0, 1), d) not in nodes, "period-four exception")
    return dict(base=b, schedule="0001", edges=records)


def verify(data):
    check(data["limits"] == {"4": 5000, "5": 2000000, "6": 200}, "bounds")
    for name in ("short_period_sums.cpp", "short_period_digits.cpp"):
        check(sha256((ROOT/"scripts"/name).read_bytes()).hexdigest() == data["sources"][name],
              "source binding")
    cases = dict(expected())
    totals = defaultdict(Counter)
    seeds = []
    for b, pattern, n, e, m, f, *ds in data["rows"]:
        digits = cases.pop((b, pattern))
        check(len(ds) == len(digits) and 0 < n <= m and e >= n-1 and f >= m-1, "sizes")
        totals[len(pattern)].update(schedules=1, targets=len(ds), vertices=n, edges=e,
                                    raw_vertices=m, raw_edges=f)
        if any(ds):
            seeds.extend(examples(b, pattern, {d: w for d, w in zip(digits, ds) if w}))
    check(not cases, "missing schedules")
    return dict(totals=totals, witnesses=seeds, supplementary=smaller_period_check())


if __name__ == "__main__":
    report = verify(json.loads(SOURCE.read_text()))
    REPORT.write_text(json.dumps(report, indent=2)+"\n")
    print(len(report["witnesses"]), "interpolation proofs", report["totals"])
