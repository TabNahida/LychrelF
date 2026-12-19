#!/usr/bin/env python3
"""Exact bounded-order classification and mixed-prime extinction controls."""

from hashlib import sha256
import json
from math import gcd, isqrt, lcm
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
BASELINE = "results/balanced_pulse_checkpoint_verification.json"
BASELINE_HASH = "4ebf9a1dc4286607ffb21bc8c1eacbcb0926771698e9bfb8684ac1d12c8f9b18"
EXPECTED = [
    (6661, 2220, 1560), (8389, 2796, 790), (9829, 1404, 322),
    (11701, 2340, 1606), (20101, 6700, 6672), (23269, 7756, 6544),
    (57781, 1284, 44), (82021, 5468, 2470), (484069, 6660, 3808),
]
TIMES = [10, 12, 30, 22, 12, 12, 16, 14, 20]


def factor(value):
    """Return a complete factorization by deterministic trial division."""
    assert value >= 1
    answer = {}
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            answer[divisor] = answer.get(divisor, 0) + 1
            value //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if value > 1:
        answer[value] = answer.get(value, 0) + 1
    return answer


def verify_factorization(value, factors):
    product = 1
    for prime, exponent in factors.items():
        assert prime >= 2 and exponent > 0
        assert all(prime % divisor for divisor in range(2, isqrt(prime) + 1))
        product *= prime ** exponent
    assert product == value


def divisors(factors):
    answer = [1]
    for prime, exponent in factors.items():
        answer = [old * prime ** power for old in answer
                  for power in range(exponent + 1)]
    return sorted(answer)


def cyclic_group(modulus, order):
    """Build the whole group, asserting the claimed exact order."""
    answer = {}
    value = 1
    for exponent in range(order):
        assert value not in answer
        answer[value] = exponent
        value = -2 * value % modulus
    assert value == 1 and len(answer) == order
    return answer


def classify():
    counts = dict(gcd_pairs=0, nontrivial=0, divisors=0, congruence=0,
                  exact_order=0, odd_root=0, positive=0)
    gcd_rows = []
    dispositions = []
    accepted = []
    prime_support = set()
    for half_quarter in range(1, 2002, 2):
        h = half_quarter
        signs = {}
        for sign in (1, -1):
            candidate_gcd = gcd(4 ** h + 1, 3 ** h - sign * 5 ** h)
            signs[sign] = candidate_gcd
            counts["gcd_pairs"] += 1
            assert gcd(candidate_gcd, 30) == 1
            if candidate_gcd == 1:
                continue
            counts["nontrivial"] += 1
            factors = factor(candidate_gcd)
            verify_factorization(candidate_gcd, factors)
            prime_support.update(factors)
            gcd_rows.append(dict(h=h, sign=sign, gcd=candidate_gcd,
                                 factors=factors))
            for modulus in divisors(factors):
                counts["divisors"] += 1
                if modulus <= 9 or modulus % 16 != 5:
                    continue
                counts["congruence"] += 1
                order = 4 * h
                assert pow(-2, order, modulus) == 1
                assert pow(-2, order // 2, modulus) == modulus - 1
                row = dict(N=modulus, h=h, sign=sign)
                obstructing = [prime for prime in factor(order)
                               if pow(-2, order // prime, modulus) == 1]
                if obstructing:
                    row.update(status="proper_divisor_order", factors=obstructing)
                    dispositions.append(row)
                    continue
                counts["exact_order"] += 1
                group = cyclic_group(modulus, order)
                exponent = group.get(3 * pow(5, -1, modulus) % modulus)
                if exponent is None or exponent % 2:
                    row.update(status="not_an_even_root_logarithm", exponent=exponent)
                    dispositions.append(row)
                    continue
                counts["odd_root"] += 1
                assert (-1) ** (exponent // 2) == sign
                if 5 in group:
                    row.update(status="stationary_positivity_fails",
                               exponent=exponent, five_exponent=group[5])
                    dispositions.append(row)
                    continue
                counts["positive"] += 1
                row.update(status="accepted", exponent=exponent)
                dispositions.append(row)
                accepted.append(dict(N=modulus, L=order, exponent=exponent,
                                     sign=sign, factors=factor(modulus)))
        assert gcd(signs[1], signs[-1]) == 1
    accepted.sort(key=lambda row: row["N"])
    assert [(r["N"], r["L"], r["exponent"]) for r in accepted] == EXPECTED
    assert counts == dict(gcd_pairs=2002, nontrivial=527, divisors=1680,
                          congruence=335, exact_order=101, odd_root=60, positive=9)
    assert len(prime_support) == 184 and max(prime_support) == 186601
    assert min(row["L"] for row in accepted) == 1284
    assert max(row["gcd"] for row in gcd_rows) == 5130276931043449
    return dict(order_bound=8004, h_bound=2001, counts=counts,
                distinct_factor_primes=len(prime_support), largest_factor_prime=max(prime_support),
                gcd_rows=gcd_rows, candidate_dispositions=dispositions, accepted=accepted)


def local_extinction(modulus, order, phase):
    """Verify one imported four-column certificate with integer margins."""
    assert phase >= 2 and phase % 2 == 0
    memory = 2 * phase - 3 + 4 * ((phase - 2) // 3)
    residue = -3 * pow(4, (phase - 2) // 2, modulus) % modulus
    intervals = {
        "C": (14 * modulus + 8 * memory + 82, 23 * modulus - 4 * memory + 1),
        "-A": (41 * modulus + 4 * memory + 63, 50 * modulus - 8 * memory - 18),
        "A": (78 * modulus + 8 * memory + 18, 87 * modulus - 4 * memory - 63),
        "-C": (105 * modulus + 4 * memory - 1, 114 * modulus - 8 * memory - 82),
    }
    hits = {name: [128 * residue - low, high - 128 * residue]
            for name, (low, high) in intervals.items()
            if low <= 128 * residue <= high}
    size_margin = modulus - 36 * memory - 105
    endpoint_margin = order // 2 - 8 - phase
    assert len(hits) == 1 and size_margin >= 0 and endpoint_margin >= 0
    return dict(N=modulus, L=order, t=phase, S=memory, w=residue,
                interval=next(iter(hits)), endpoint_margins_times_128=next(iter(hits.values())),
                local_size_margin=size_margin, usable_start_margin=endpoint_margin,
                extinction_by=phase + 4)


def family_controls():
    rows = []
    for prime, order, exponent, lift in [(109, 36, 28, 95), (4441, 2220, 1588, 2694)]:
        verify_factorization(prime, {prime: 1})
        group = cyclic_group(prime, order)
        assert group[3 * pow(5, -1, prime) % prime] == exponent
        assert (pow(-2, order, prime * prime) - 1) // prime == lift
        assert lift != 0
        rows.append(dict(prime=prime, order=order, ratio_exponent=exponent,
                         lifting_coefficient=lift, five_exponent=group.get(5),
                         order_quotient_residues={q: pow(-2, order // q, prime)
                                                 for q in factor(order)}))
    assert rows[0]["five_exponent"] is None
    assert gcd(36, 2220) == 12 and 28 % 12 == 1588 % 12 == 4
    assert gcd(109, 2220) == gcd(4441, 36) == gcd(109, 4441) == 1
    assert lcm(36, 2220) == 6660
    exponent_classes = []
    for a in range(1, 5):
        for b in range(1, 3):
            residue = pow(109, a, 16) * pow(4441, b, 16) % 16
            assert (residue == 5) == ((a + 2 * b) % 4 == 3)
            exponent_classes.append(dict(a_mod_4=a % 4, b_mod_2=b % 2,
                                         N_mod_16=residue))
    cutoff = 2 ** 44
    upper_generators = {"a_at_least_5_b_positive": 109 ** 5 * 4441,
                        "a_positive_b_at_least_5": 109 * 4441 ** 5,
                        "a_at_least_3_b_at_least_2": 109 ** 3 * 4441 ** 2}
    assert all(value > cutoff for value in upper_generators.values())
    exceptions = []
    for a, b, phase in [(1, 1, 20), (1, 3, 42)]:
        modulus = 109 ** a * 4441 ** b
        order = 6660 * 109 ** (a - 1) * 4441 ** (b - 1)
        assert modulus < cutoff
        assert pow(-2, order, modulus) == 1
        assert all(pow(-2, order // q, modulus) != 1 for q in factor(order))
        assert pow(-2, order // 2, modulus) == modulus - 1
        exceptions.append(dict(a=a, b=b, certificate=local_extinction(modulus, order, phase)))
    return dict(local_prime_certificates=rows, exponent_congruence_controls=exponent_classes,
                order_multiplier=6660, cutoff=cutoff, exponent_tail_lower_bounds=upper_generators,
                subcutoff_exceptions=exceptions)


def insufficient_gcd_control():
    modulus, h = 3597109, 135
    assert modulus == 61 * 109 * 541 and modulus % 16 == 5
    assert gcd(4 ** h + 1, 3 ** h - 5 ** h) % modulus == 0
    group = cyclic_group(modulus, 4 * h)
    assert 5 not in group and 3 * pow(5, -1, modulus) % modulus not in group
    local = []
    for prime, order, exponent in [(61, 60, 44), (109, 36, 28), (541, 540, 148)]:
        subgroup = cyclic_group(prime, order)
        assert subgroup[3 * pow(5, -1, prime) % prime] == exponent
        assert exponent % 4 == 0
        local.append(dict(prime=prime, order=order, ratio_exponent=exponent))
    assert 44 % gcd(60, 36) == 8 and 28 % gcd(60, 36) == 4
    return dict(N=modulus, L=4 * h, local_data=local,
                incompatible_common_divisor=12, residues=[8, 4])


def main():
    assert sha256((ROOT / BASELINE).read_bytes()).hexdigest() == BASELINE_HASH
    result = dict(status="bounded_order_classification_and_mixed_prime_extinction_verified",
                  scope="Qualifying odd-root first-pulse extinction; no ordinary Lychrel claim.",
                  classification=classify(),
                  finite_extinction=[local_extinction(n, order, phase)
                                     for (n, order, _), phase in zip(EXPECTED, TIMES)],
                  mixed_prime_family=family_controls(),
                  signed_gcd_insufficiency=insufficient_gcd_control())
    sources = [
        BASELINE,
        "docs/odd-pulse-residual-arithmetic.md",
        "scripts/odd-pulse-residual-arithmetic-controls.py",
        "docs/odd-prime-power-families.md",
        "docs/odd-pulse-local-phase-arithmetic.md",
        "docs/odd-pulse-short-memory-fatal-words.md",
        "docs/odd-pulse-four-column-paired-endpoints.md",
        "docs/odd-pulse-critical-root-cocycle.md",
        "docs/odd-pulse-balanced-orbit-cover.md",
        "results/odd_pulse_balanced_orbit_cover.json",
    ]
    result["source_sha256"] = {path: sha256((ROOT / path).read_bytes()).hexdigest()
                               for path in sources}
    output = ROOT / "results/odd-pulse-residual-arithmetic-controls.json"
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(dict(status=result["status"], **result["classification"]["counts"],
                          order_lower_bound=1284, mixed_prime_subcutoff_exceptions=2)))


if __name__ == "__main__":
    main()
