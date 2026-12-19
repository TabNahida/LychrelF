"""Independent raw-column, conic, orbit, and lifting replay for short suffixes.

No producer, symbolic-coordinate, norm, hierarchy, or acceleration helper
is imported. All source bindings and all saved carry cases are checked.
"""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LOOP = tuple(map(int, "00001100"))


def add(*rows):
    return tuple(map(sum, zip(*rows)))


def scale(row, value):
    return tuple(x*value for x in row)


def sub(first, second):
    return add(first, scale(second, -1))


P = (F(1), F(0), F(0), F(0))
T = (F(0), F(1), F(0), F(0))
B = (F(0), F(0), F(1), F(0))
ONE = (F(0), F(0), F(0), F(1))


def columns(p, t, old, new, base, one):
    cl, cr, dl, dr, el, er, hl, hr = old
    a, b, c, d, e, f, g, h = new
    sy = add(p, scale(one, -hl), scale(base, g))
    high = add(sy, scale(one, h), scale(base, -hr))
    inner = add(scale(high, 2), scale(one, cl+b+dl), scale(base, -a-cr-c), t)
    low = scale(add(sy, scale(inner, -2), scale(one, -el-f), scale(base, e+er)), F(1, 4))
    zl = add(low, high, scale(one, cl), scale(base, -a))
    zr = add(low, high, scale(one, b), scale(base, -cr))
    fl = add(zl, zr, scale(one, dl), scale(base, -c))
    fr = add(zl, zr, scale(one, d), scale(base, -dr))
    yl = add(fl, t, scale(one, el), scale(base, -e))
    yr = add(fl, t, scale(one, f), scale(base, -er))
    assert add(yl, yr, scale(one, hl), scale(base, -g)) == p
    return low, high, zl, zr, fl, fr, yl, yr


def admissible_cases():
    result = []
    all_bits = list(product((0, 1), repeat=8))
    first = [s for s in all_bits if (s[0], s[2], s[4], s[6]) == (0, 0, 1, 0)]
    for length in range(3):
        paths = [()] if length == 0 else [(a,) for a in first] if length == 1 else product(first, all_bits)
        for path in paths:
            bits = path[-1] if path else LOOP
            text = ["".join(map(str, s)) for s in path]
            if bits[0] == bits[1] and bits[2] == bits[3]:
                result.append((tuple(text), "odd"))
            if path:
                old = path[-2] if length == 2 else LOOP
                if (bits[0] == old[1] and bits[1] == old[0] and bits[2] == old[3]
                        and bits[3] == old[2] and bits[4] == bits[5] and bits[6] == bits[7]):
                    result.append((tuple(text), "even"))
    return result


def derive(path, parity):
    p, t, old = P, T, LOOP
    high = None
    for word in path:
        new = tuple(map(int, word))
        digits = columns(p, t, old, new, B, ONE)
        p, high, t, old = digits[0], digits[1], digits[5], new
    form = add(scale(t, 4), scale(p, -1), scale(ONE, 2*old[4]+old[6]),
               scale(B, -2*old[5]-old[7])) if parity == "odd" else sub(p, high)
    initial = []
    p0, t0 = (F(1, 16), F(-1, 8)), (F(5, 8), F(-1, 4))
    for n in range(3):
        initial.append([v*4**n for v in add(scale(p0, form[0]), scale(t0, form[1]), form[2:])])
        p0, t0 = (scale(add(scale(p0, -3), scale(t0, -2), (F(2), F(-2))), F(1, 4)),
                  scale(add(scale(p0, 2), scale(t0, -4), (F(4), F(-4))), F(1, 4)))
    den = lcm(*(v.denominator for pair in initial for v in pair))
    common = gcd(*(int(v*den) for pair in initial for v in pair))
    factor = F(den, common)
    pairs = [[int(v*factor) for v in pair] for pair in initial]
    a, c, d, e = form
    u, v = (2*a+8*c)/15+d, -(2*a+8*c)/15+e
    dual = (4*a*a+2*a*c+4*c*c)/15
    norm = [u*u-dual*F(8, 120), 2*u*v-dual*F(29, 120), v*v-dual*F(38, 120)]
    aa, cc, dd, ee = [x*factor/16 for x in form]
    j, k = 15*dd+2*aa+8*cc, 15*ee-2*aa-8*cc
    h = 4*aa*aa+2*aa*cc+4*cc*cc
    conic = [F(225*38), F(-225*29), F(225*8), 240*(-76*j+29*k),
             240*(29*j-16*k), 256*(38*j*j-29*j*k+8*k*k)-3000*h]
    den = lcm(*(x.denominator for x in conic))
    integers = [int(x*den) for x in conic]
    common = gcd(*integers)
    return form, factor, pairs, norm, [x//common for x in integers], dual


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def verify_operators():
    h = [[-3, -2, 2, -2], [2, -4, 4, -4], [0, 0, 4, 0], [0, 0, 0, 4]]
    h2, h3 = matmul(h, h), matmul(matmul(h, h), h)
    assert all(h3[i][j]+3*h2[i][j]-12*h[i][j]-64*(i == j) == 0
               for i in range(4) for j in range(4))
    a, q = [[F(-3, 4), F(-1, 2)], [F(1, 2), F(-1)]], [[4, -1], [-1, 4]]
    assert matmul(matmul(list(map(list, zip(*a))), q), a) == q
    f = [[F(-17, 240), F(1, 120)], [F(11, 120), F(17, 60)]]
    inverse = [[F(-68, 5), F(2, 5)], [F(22, 5), F(17, 5)]]
    assert matmul(f, inverse) == [[1, 0], [0, 1]]
    return h


def orbit_check(data):
    q, states = data["modulus"], data["states"]
    assert states and len(set(map(tuple, states))) == len(states)
    for before, after in zip(states, states[1:]+[data["closing_state"]]):
        a, b, c = before
        assert after == [b, c, (64*a+12*b-3*c) % q]
        assert all(0 <= v < q for v in before)
    assert data["closing_state"] == states[0]
    return {s[0] for s in states}


def all_targets(z):
    z = abs(z)
    assert z
    while z % 2 == 0:
        z //= 2
    divisors = set()
    for d in range(1, isqrt(z)+1):
        if z % d == 0:
            divisors.update((d, -d, z//d, -z//d))
    return sorted(divisors)


def loop_limit(base):
    if base < 2 or base % 16 != 2:
        return None
    value, exponent = 8*base*base+29*base+38, 0
    while value % 2 == 0:
        value //= 2
        exponent += 1
    return (exponent-4)//2


def reverse_width(n, b, width):
    result = 0
    for _ in range(width):
        n, digit = divmod(n, b)
        result = result*b+digit
    assert n == 0
    return result


def raw_case(n, base, case):
    limit = loop_limit(base)
    if limit is None or n > limit:
        return False, "outside_exact_chain_domain", None
    p, t, old = (F(base+2, 4),), (F(base-2, 2),), tuple(map(int, "10001110"))
    lows, highs, last = [p[0]], [], None
    path = [LOOP]*(n+1)+[tuple(map(int, w)) for w in case["suffix"]]
    for depth, new in enumerate(path):
        values = columns(p, t, old, new, (F(base),), (F(1),))
        if not all(v[0].denominator == 1 and 0 <= v[0] < base for v in values):
            return False, "failed_digit_edge", depth
        even_symmetry = (new[:2] == (old[1], old[0]) and new[2:4] == (old[3], old[2])
                         and new[4] == new[5] and new[6] == new[7])
        last = even_symmetry and values[0] == values[1]
        p, t, old = values[0], values[5], new
        lows.append(p[0])
        highs.append(values[1][0])
    if case["parity"] == "odd":
        middle = 2*t[0]+old[4]-base*old[5]
        accepted = (old[0] == old[1] and old[2] == old[3] and 0 <= middle < base
                    and 2*middle+old[6]-base*old[7] == p[0])
    else:
        accepted = last
    if not accepted:
        return False, "failed_center", None
    digits = list(map(int, highs+list(reversed(lows[:-1] if case["parity"] == "even" else lows))))
    width, value = len(digits), 0
    for digit in digits:
        value = value*base+digit
    original, stages = value, []
    for ell in (width, width+1):
        z = value+base*reverse_width(value, base, ell)+base-1-base**ell
        assert 0 <= z < base**(ell+1)
        value = z+1+reverse_width(z, base, ell+1)
        stages.append({"central_value": str(z), "image_value": str(value)})
    assert value == (base-1)*base**(width+1)+base*original
    return True, "accepted", {"base": base, "width": width, "digits_most_first": digits,
                               "value": str(original), "stages": stages}


def main():
    source = "results/dyadic_short_suffixes.json"
    data = json.loads((ROOT/source).read_text())
    for name, expected in data["source_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    verify_operators()
    transfer = [[0, 1, 0], [0, 0, 1], [64, 12, -3]]
    b = [[21, 4, -1], [-64, 9, 7], [448, 20, -12]]
    assert data["transfer_matrix"] == transfer and data["lifting_B"] == b
    assert data["lifting_prime"] == 3 and data["lifting_exponent"] == 3
    assert matmul(matmul(transfer, transfer), transfer) == [[(i == j)+3*b[i][j] for j in range(3)] for i in range(3)]
    assert data["recurrence_newest_first"] == [-3, 12, 64]
    assert data["hierarchy_index_cutoff"] is None and data["base_cutoff"] is None
    seen, group_keys, checks = [], set(), []
    counts = Counter()
    for index, row in enumerate(data["groups"]):
        key = tuple(map(tuple, row["initial_pairs"]))
        assert key not in group_keys
        group_keys.add(key)
        for case in row["cases"]:
            form, factor, initial, norm, conic, dual = derive(case["suffix"], case["parity"])
            assert initial == row["initial_pairs"]
            seen.append((tuple(case["suffix"]), case["parity"]))
        representative = row["cases"][0]
        form, factor, initial, norm, conic, dual = derive(representative["suffix"], representative["parity"])
        assert list(map(str, form)) == row["suffix_center_form"]
        assert str(factor) == row["normalization_scale"] and str(dual) == row["dual_norm"]
        assert list(map(str, norm)) == row["necessary_norm_polynomial"]
        assert conic == row["conic_coefficients"] and conic[-1]
        assert all(pair[0] % 2 for pair in initial)
        proof, candidates = row["proof"], set()
        counts[proof["method"]] += 1
        if proof["method"] == "norm_bound":
            a, bb, c = norm
            boundary = proof["maximum_base"]+1
            assert a > 0 and 2 <= boundary <= 16
            assert a*boundary**2+bb*boundary+c > 0 and 2*a*boundary+bb > 0
            assert str(a*boundary**2+bb*boundary+c) == proof["positive_polynomial_at_boundary"]
            assert str(2*a*boundary+bb) == proof["positive_derivative_at_boundary"]
            for base in range(2, boundary, 16):
                for n in range(loop_limit(base)+1):
                    if initial[n][0]*base+initial[n][1] == 0:
                        candidates.add((n, base))
        else:
            assert proof["method"] == "odd_conic_divisors_and_lifting"
            targets = all_targets(conic[-1])
            assert targets == proof["initial_targets"]
            for orbit in proof["modular_rejections"]:
                residues = orbit_check(orbit)
                assert orbit["states"][0] == [p[0] % orbit["modulus"] for p in initial]
                rejected = [t for t in targets if t % orbit["modulus"] not in residues]
                assert rejected == orbit["excluded_targets"]
                targets = [t for t in targets if t not in rejected]
                counts["modular_states"] += len(orbit["states"])
            assert targets == proof["remaining_targets"]
            orbit_check(proof["mod3_orbit"])
            assert proof["mod3_orbit"]["modulus"] == 3
            assert proof["mod3_orbit"]["states"][0] == [p[0] % 3 for p in initial]
            assert len(proof["mod3_orbit"]["states"]) == 3
            values = {i: F(pair[0]) for i, pair in enumerate(initial)}
            for n in (3, 4):
                values[n] = -3*values[n-1]+12*values[n-2]+64*values[n-3]
            for n in (-1, -2, -3):
                values[n] = (values[n+3]+3*values[n+2]-12*values[n+1])/64
            assert [x["target"] for x in proof["lifting_certificates"]] == targets
            for lift in proof["lifting_certificates"]:
                r, target = lift["anchor_index"], lift["target"]
                assert -3 <= r <= 2 and values[r] == target
                vector = [values[r+j] for j in range(3)]
                assert all(v.denominator == 1 for v in vector)
                assert vector == lift["anchor_vector"]
                assert [i for i, s in enumerate(proof["mod3_orbit"]["states"]) if s[0] == target % 3] == [r % 3]
                derivative = sum(x*y for x, y in zip(b[0], vector))
                assert derivative == lift["projected_derivative"] and derivative % 3
                assert lift["permitted_nonnegative_indices"] == ([r] if r >= 0 else [])
                counts["lifting_certificates"] += 1
                counts["negative_anchors"] += r < 0
                if r >= 0:
                    c, d = initial[r]
                    if d % c == 0 and -d//c >= 2:
                        candidates.add((r, -d//c))
        for n, base in sorted(candidates):
            for case in row["cases"]:
                accepted, reason, detail = raw_case(n, base, case)
                checks.append((index, n, base, case, accepted, reason, detail))
    assert Counter(seen) == Counter(admissible_cases())
    assert len(seen) == data["candidate_carry_words_with_parity"] == 1094
    assert len(group_keys) == data["center_recurrence_groups"] == 502
    assert data["maximum_suffix_edges"] == 2
    assert len(checks) == len(data["exact_candidate_checks"])
    accepted_records = []
    for check, record in zip(checks, data["exact_candidate_checks"]):
        index, n, base, case, accepted, reason, detail = check
        assert (record["group"], record["repetitions"], record["base"]) == (index, n, base)
        assert record["suffix"] == case["suffix"] and record["parity"] == case["parity"]
        assert record["accepted"] == accepted
        if accepted:
            assert record["integer_witness"] == detail
            accepted_records.append(record)
        else:
            assert record["reason"] == reason
            if reason == "failed_digit_edge":
                assert record["depth"] == detail
    assert data["accepted"] == accepted_records and len(accepted_records) == 2
    report = {
        "status": "independent_all_index_short_suffix_validation_passed",
        "raw_column_cases": len(seen), "center_recurrence_groups": len(group_keys),
        **dict(counts), "exact_candidate_replays": len(checks), "integer_core_witnesses": len(accepted_records),
        "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in (
            source, "scripts/validate_dyadic_short_suffixes.py", "docs/dyadic-short-suffixes.md")},
        "scope": "Independent raw-column derivation of all cases, primitive conics, norm bounds, closed modular orbits, backward anchors, lifting identities, and finite integer replays. The all-index proof uses the documented divisibility and binomial arguments; no infinite claim is inferred from finite sampling.",
    }
    (ROOT/"results/dyadic_short_suffixes_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ("source_sha256", "scope")}))


if __name__ == "__main__":
    main()
