"""Exact constant-center inflation for even-base raw plateau chains.

This construction preserves a fixed finite predecessor history. Matching
seed residues does not establish maximal history or seed reachability.
"""

from math import gcd

from .raw_plateau_completion import completion_problem
from .raw_plateau_history import compressed_step, seed_residue


def bulk_digit(base, digit):
    """Uniform interior digit after two carry-stabilized additions."""
    if type(base) is not int or base < 4 or base % 2:
        raise ValueError("an even base at least four is required")
    if type(digit) is not int or not 0 <= digit < base:
        raise ValueError("a legal base digit is required")
    first = int(2 * digit >= base)
    middle = 2 * digit - (base - 1) * first
    second = int(2 * middle >= base)
    return 2 * middle - (base - 1) * second


def uniform_center_problem(depth=11, outer=3, drive=1, timeout_ms=15000):
    """One bounded formula with a protected, nonzero constant center."""
    if type(outer) is not int or outer < 1:
        raise ValueError("a positive outer width is required")
    length = 3 * depth + 4
    width = 2 * outer + length + 1
    problem = completion_problem(1634, depth, width, drive=drive, timeout_ms=timeout_ms)
    bits, row = problem["bit_width"], problem["variables"][0]
    # Every radial sum has this representative: low=0 for sums<=b-1,
    # or high=b-1 for sums>=b-1. No radial dynamics is excluded.
    assertions = [f"(assert (or (= {row[i]} (_ bv0 {bits})) "
                  f"(= {row[-1-i]} (_ bv1633 {bits}))))" for i in range(outer)]
    assertions += [f"(assert (= {row[i]} {row[outer]}))"
                   for i in range(outer + 1, outer + length)]
    assertions += [f"(assert (bvugt {row[outer]} (_ bv0 {bits})))",
                   f"(assert (bvult {row[outer]} (_ bv1633 {bits})))"]
    problem["smt2"] = problem["smt2"].replace("(check-sat)", "\n".join(assertions) + "\n(check-sat)")
    problem["uniform_center"] = {"outer_width": outer, "center_length": length}
    return problem


def center_records(chain, base, outer, center_length):
    """Check a small chain and expose the protected center at each phase."""
    if not chain or center_length < 3 * (len(chain) - 1) + 1:
        raise ValueError("the center must remain nonempty through the chain")
    records = []
    digit = chain[0][outer + 1]
    for phase, word in enumerate(chain):
        flank, length = outer + 2 * phase, center_length - 3 * phase
        if len(word) != 1 + 2 * flank + length or word[0] != 1:
            raise ValueError("a chain word has the wrong width or low digit")
        value = word[1:]
        if any(type(item) is not int or not 0 <= item < base for item in value):
            raise ValueError("an illegal chain digit was supplied")
        if value[flank:flank + length] != [digit] * length:
            raise ValueError("the claimed protected center is not constant")
        if phase and compressed_step(chain[phase - 1][1:], base) != value:
            raise ValueError("the supplied small chain is not a raw plateau chain")
        records.append({"phase": phase, "flank_width": flank, "center_length": length,
                        "center_digit": digit, "low_flank": value[:flank],
                        "high_flank": value[flank + length:]})
        digit = bulk_digit(base, digit)
    return records


def inflate_records(records, extra):
    """Expand a checked constant-center chain by any nonnegative extra length."""
    if type(extra) is not int or extra < 0:
        raise ValueError("a nonnegative integer insertion length is required")
    return [[1] + row["low_flank"] + [row["center_digit"]] * (row["center_length"] + extra)
            + row["high_flank"] for row in records]


def alignment_classes(base, output_width, actual_residue, center_digit, period):
    """All residue classes of insertions matching the width-dependent seed residue.

The caller supplies a period of the exact seed residue. Requiring 3 not to
    divide b-1 makes 4**period==1 a sufficient period check here.
    """
    modulus = base - 1
    if (base < 4 or base % 2 or gcd(3, modulus) != 1 or period < 1
            or pow(4, period, modulus) != 1
            or gcd(period * center_digit, modulus) != 1):
        raise ValueError("an invertible center and verified seed-residue period are required")
    inverse = pow(period * center_digit, -1, modulus)
    rows = []
    for remainder in range(period):
        target = seed_residue(base, output_width + remainder)
        quotient = ((target - actual_residue - remainder * center_digit) * inverse) % modulus
        extra = remainder + period * quotient
        rows.append({"remainder": remainder, "quotient": quotient, "extra_digits": extra,
                     "matched_residue": target})
    return sorted(rows, key=lambda row: row["extra_digits"])
