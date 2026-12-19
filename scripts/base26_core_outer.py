"""Enumerate fixed outer blocks for the two-step maximum/zero shell map.

This is a bounded exhaustive search over binary carry words, not a claim
that a compatible core exists. The proof of completeness for each searched
width and the obstruction when base == 1 modulo 3 are documented in
``docs/base26-core-analysis.md``.
"""

import argparse
import itertools
import json
from pathlib import Path


def reverse_width(value, base, width):
    assert 0 <= value < base ** width
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = result * base + digit
    return result


def word(value, base, width):
    assert base <= 36
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    digits = []
    for _ in range(width):
        value, digit = divmod(value, base)
        digits.append(alphabet[digit])
    assert value == 0
    return "".join(reversed(digits))


def verify_outer(base, width, u):
    bound = base ** width
    suffix_bound = base ** (width - 1)
    if not suffix_bound <= u < bound:
        return None
    p = bound + suffix_bound - 1 - u
    numerator = p - u - 1
    reversed_v, remainder = divmod(numerator, base)
    if remainder or not 0 <= reversed_v < suffix_bound:
        return None
    v = reverse_width(reversed_v, base, width - 1)
    reversed_u = reverse_width(u, base, width)
    q = v + reversed_u
    if not suffix_bound <= p < bound or not 0 <= q < bound:
        return None
    if p + reverse_width(q, base, width) + 1 != base * (u + 1):
        return None
    if reversed_u + reverse_width(p, base, width) != bound:
        return None
    carry = 0
    carries = [0]
    for position in range(width):
        total = (v // base ** position % base
                 + reversed_u // base ** position % base + carry)
        carry = total // base
        carries.append(carry)
    assert carry == 0
    return {
        "base": base, "prefix_width": width,
        "U": word(u, base, width), "V": word(v, base, width - 1),
        "P": word(p, base, width), "Q": word(q, base, width),
        "values": {"u": u, "v": v, "p": p, "q": q},
        "addition_carries_least_first": carries,
        "A_endpoints_differ": u // suffix_bound != v % base,
        "H_endpoints_differ": p // suffix_bound != q % base,
    }


def search_outer(base, width):
    assert base >= 2 and width >= 2
    bound = base ** width
    suffix_bound = base ** (width - 1)
    accepted = []
    tested = 0
    for bits in itertools.product((0, 1), repeat=width - 1):
        tested += 1
        carry_word = 0
        for bit in bits:
            carry_word = carry_word * base + bit
        numerator = 2 * (bound + suffix_bound) - (base * base - 1) * carry_word
        u_plus_one, remainder = divmod(numerator, base + 2)
        if remainder:
            continue
        result = verify_outer(base, width, u_plus_one - 1)
        if result is not None:
            assert result["addition_carries_least_first"][1:-1] == list(bits)
            result["carry_word"] = "".join(map(str, bits))
            accepted.append(result)
    return {"base": base, "prefix_width": width,
            "tested_carry_words": tested, "accepted": accepted}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-base", type=int, default=2)
    parser.add_argument("--max-base", type=int, default=36)
    parser.add_argument("--max-width", type=int, default=12)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not 2 <= args.min_base <= args.max_base <= 36 or args.max_width < 2:
        parser.error("require 2 <= min-base <= max-base <= 36 and max-width >= 2")
    rows = [search_outer(base, width)
            for base in range(args.min_base, args.max_base + 1)
            for width in range(2, args.max_width + 1)]
    report = {
        "status": "exhaustive_bounded_outer_shell_search",
        "minimum_base": args.min_base, "maximum_base": args.max_base,
        "minimum_prefix_width": 2, "maximum_prefix_width": args.max_width,
        "scope": "outer equations only; compatible core closure is a separate requirement",
        "proof_document": "docs/base26-core-analysis.md",
        "tested_carry_words": sum(row["tested_carry_words"] for row in rows),
        "accepted_outer_count": sum(len(row["accepted"]) for row in rows),
        "rows": rows,
    }
    encoded = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
        print(json.dumps({key: value for key, value in report.items() if key != "rows"}))
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
