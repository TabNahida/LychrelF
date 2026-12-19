"""Check quadratic-character obstructions to compatible outer-shell bases."""

from collections import Counter
import json
from math import gcd
from pathlib import Path


def jacobi(numerator, denominator):
    if denominator <= 0 or denominator % 2 == 0:
        raise ValueError("Jacobi denominator must be positive and odd")
    a, n, sign = numerator % denominator, denominator, 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        a, n = n, a
        if a % 4 == n % 4 == 3:
            sign = -sign
        a %= n
    return sign if n == 1 else 0


def prime_factors(number):
    result = []
    divisor = 2
    while divisor * divisor <= number:
        if number % divisor == 0:
            result.append(divisor)
            while number % divisor == 0:
                number //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if number > 1:
        result.append(number)
    return result


def character_obstruction(base):
    modulus = 2 * base + 7
    if gcd(3, modulus) != 1:
        return {"reason": "three_is_not_a_unit", "modulus": modulus}
    factors = prime_factors(modulus)
    forbidden = [p for p in factors if p % 24 in (17, 19)]
    if forbidden:
        return {"reason": "quadratic_character_forbids_three", "modulus": modulus,
                "prime_witness": forbidden[0]}
    odd = [p for p in factors if p % 24 in (5, 7)]
    even = [p for p in factors if p % 24 in (13, 23)]
    if odd and even:
        return {"reason": "incompatible_exponent_parities", "modulus": modulus,
                "odd_exponent_prime": odd[0], "even_exponent_prime": even[0]}
    return None


def main():
    source = Path("results/outer_base_arithmetic_bases2_20000.json")
    survey = json.loads(source.read_text())
    rows = survey["rows"]
    class_checks = character_checks = 0
    rejected = Counter()
    by_residue = Counter()
    admissible_core_residue = Counter()
    all_primes = set()
    examples = {}
    for row in rows:
        base = row["base"]
        if base % 2:
            continue
        modulus = 2 * base + 7
        if base % 12 == 6:
            assert modulus % 24 == 19
            assert jacobi(-2, modulus) == 1 and jacobi(3, modulus) == -1
            assert not row["outer_shell_exists"]
            class_checks += 1
        obstruction = character_obstruction(base)
        if obstruction:
            assert not row["outer_shell_exists"]
            rejected[obstruction["reason"]] += 1
            examples.setdefault(obstruction["reason"], {"base": base, **obstruction})
        if row["outer_shell_exists"]:
            assert base % 12 in (0, 2, 8)
            by_residue[base % 12] += 1
        if base % 12 == 2:
            admissible_core_residue["total"] += 1
            admissible_core_residue["character_rejected" if obstruction else "not_character_rejected"] += 1
            if row["outer_shell_exists"]:
                admissible_core_residue["outer_shell_exists"] += 1
        all_primes.update(prime_factors(modulus))
        character_checks += 1

    prime_checks = 0
    for prime in sorted(all_primes - {2, 3}):
        # Euler's criterion independently checks the Jacobi implementation
        # and the mod-24 table on each prime encountered in the old survey.
        for number in (-2, 3):
            residue = pow(number, (prime - 1) // 2, prime)
            legendre = -1 if residue == prime - 1 else residue
            assert jacobi(number, prime) == legendre
            prime_checks += 1
        q_character = 1 if prime % 8 in (1, 3) else -1
        three_character = 1 if prime % 12 in (1, 11) else -1
        assert (jacobi(-2, prime), jacobi(3, prime)) == (q_character, three_character)

    report = {
        "status": "outer_quadratic_character_obstructions_verified",
        "proof_document": "docs/outer-quadratic-obstructions.md",
        "source_survey": str(source), "new_base_scan_performed": False,
        "universal_outer_necessary_base_residues_modulo_12": [0, 2, 8],
        "universal_exact_two_map_shell_necessary_base_residue_modulo_12": 2,
        "base_six_modulo_twelve_checks": class_checks,
        "even_base_comparisons_with_existing_survey": character_checks,
        "prime_euler_criterion_checks": prime_checks,
        "quadratic_obstruction_counts": dict(rejected),
        "existing_outer_successes_by_base_modulo_12": dict(sorted(by_residue.items())),
        "admissible_core_residue_summary": dict(admissible_core_residue),
        "example_obstructions": examples,
        "forbidden_prime_residues_modulo_24": [17, 19],
        "incompatible_prime_residue_groups_modulo_24": [[5, 7], [13, 23]],
        "sufficiency_claimed": False, "novelty_claimed": False,
    }
    output = Path("results/outer_quadratic_obstructions.json")
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
