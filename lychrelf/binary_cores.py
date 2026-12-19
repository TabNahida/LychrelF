"""Exact finite-core certificates for four-phase binary Lychrel families.

The proof in ``docs/binary-core-dynamics.md`` turns two finite-width bit
reversals into an infinite-step theorem. A passing core gives
``A_k = 10 1^k W 0^(k+1)`` with ``T^4(A_k) = A_(k+1)`` for every k >= 2.
No trajectory fitting or mathematical novelty claim is involved.
"""

from .certificates import verify_affine_family


def _integer(value: int, name: str, minimum: int = 0) -> None:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be an integer")
    if value < minimum:
        raise ValueError(f"{name} must be at least {minimum}")


def reverse_bits(value: int, width: int) -> int:
    """Reverse exactly width bits, including leading zeros of the input."""
    _integer(width, "width", 1)
    _integer(value, "value")
    if value >= 1 << width:
        raise ValueError("value does not fit its declared width")
    result = 0
    for _ in range(width):
        result = (result << 1) | (value & 1)
        value >>= 1
    return result


def _core_step(value: int, width: int) -> dict:
    reversal = reverse_bits(value, width)
    if value % 2 != 1:
        raise ValueError("the core must end with one")
    bound = 1 << width
    c = value - bound + 2 * reversal + 2
    central = 2 * c - 1
    reverse_central = reverse_bits(central, width + 2)
    image = c + reverse_central - 2 * bound
    return {
        "width": width,
        "value": value,
        "reversal": reversal,
        "c": c,
        "central_word": format(central, f"0{width + 2}b"),
        "central_reversal": reverse_central,
        "image": image,
        "image_width": width + 1,
        "image_fits_width": 0 <= image < 2 * bound,
        "image_is_odd": bool(image % 2),
    }


def binary_core_map(value: int, width: int) -> int:
    """Return F_width(value); the result need not fit width+1 or be odd.

    The input must be odd and fit its explicitly stated positive width.
    A failure of output width or oddness limits word-level iteration, but
    does not invalidate the underlying two-step integer identity.
    """
    return _core_step(value, width)["image"]


def _word(core: str) -> tuple[int, int]:
    if not isinstance(core, str):
        raise TypeError("core must be a binary word string")
    if not core or any(bit not in "01" for bit in core):
        raise ValueError("core must be a nonempty binary word")
    if core[-1] != "1":
        raise ValueError("the core must end with one")
    return int(core, 2), len(core)


def verify_binary_core(core: str) -> dict:
    """Check the documented sufficient theorem for this fixed-width core.

    Passing proves a family for all k >= 2; rejection says only that this
    four-phase criterion does not apply. No finite seed entry is asserted.
    Leading zeros are significant and retained in both core-map steps.
    """
    value, width = _word(core)
    first = _core_step(value, width)
    result = {
        "status": "binary_core_criterion_not_satisfied",
        "core": core,
        "base": 2,
        "minimum_k": 2,
        "period": 4,
        "first_step": first,
        "expected_second_image": (1 << (width + 1)) + 2 * value,
        "seed_prefix_verified": False,
        "proof_document": "docs/binary-core-dynamics.md",
        "novelty_claimed": False,
    }
    if not first["image_fits_width"]:
        result["failure"] = "first_image_exceeds_core_width"
        return result
    if not first["image_is_odd"]:
        result["failure"] = "first_image_is_even"
        return result
    second = _core_step(first["image"], width + 1)
    result["second_step"] = second
    if second["image"] != result["expected_second_image"]:
        result["failure"] = "four_step_return_identity_fails"
        return result
    result.update({
        "status": "verified_binary_core",
        "first_image_core": format(first["image"], f"0{width + 1}b"),
        "return_core": "1" + core + "0",
        "identity": "T_2^4(A_k(W)) = A_(k+1)(W) for every k >= 2",
        "nonpalindrome_witnesses": [
            "Phases 0 and 2 begin with 1 and end with 0.",
            "Phases 1 and 3 begin with 11 and end with 01.",
        ],
    })
    return result


def _verified(core: str, k: int) -> dict:
    _integer(k, "k", 2)
    certificate = verify_binary_core(core)
    if certificate["status"] != "verified_binary_core":
        raise ValueError(f"core does not satisfy the theorem: {certificate['failure']}")
    return certificate


def binary_core_phases(core: str, min_k: int = 2) -> list[dict]:
    """Construct exact affine RLE phases with k = min_k + m, m >= 0."""
    certificate = _verified(core, min_k)
    phases = []

    def fixed(word):
        return [(int(bit), 1, 0) for bit in word]

    def variable(bit, offset):
        return [(bit, min_k + offset, 1)]

    def append(label, runs):
        merged = []
        for digit, initial, growth in runs:
            if merged and merged[-1][0] == digit:
                previous = merged[-1]
                merged[-1] = (digit, previous[1] + initial, previous[2] + growth)
            else:
                merged.append((digit, initial, growth))
        # At min_k=2, the empty 1^(k-2) run merges with the final one
        # of the central word. Every canonical run therefore stays positive.
        assert all(initial > 0 for _, initial, _ in merged)
        phases.append({
            "phase": len(phases),
            "label": label,
            "digits_most_first": [digit for digit, _, _ in merged],
            "initial_lengths": [initial for _, initial, _ in merged],
            "growth_per_cycle": [growth for _, _, growth in merged],
        })

    for label, word, step in (
        ("A", core, certificate["first_step"]),
        ("C", certificate["first_image_core"], certificate["second_step"]),
    ):
        append(label, fixed("10") + variable(1, 0) + fixed(word) + variable(0, 1))
        append("B" if label == "A" else "D",
               fixed("11") + variable(0, -1) + fixed(step["central_word"])
               + variable(1, -2) + fixed("01"))
    return phases


def binary_core_family(core: str, k: int = 2) -> tuple[tuple[int, ...], ...]:
    """Return the four canonical phase words, least significant digit first."""
    return tuple(tuple(digit for digit, length in zip(
        phase["digits_most_first"], phase["initial_lengths"])
        for _ in range(length))[::-1] for phase in binary_core_phases(core, k))


def binary_core_seed(core: str, k: int = 2) -> int:
    """Return A_k(W), requiring a core that satisfies the sufficient theorem."""
    _verified(core, k)
    return int("10" + "1" * k + core + "0" * (k + 1), 2)


def certify_binary_core(core: str, min_k: int = 2) -> dict:
    """Independently recheck the phase templates with the polynomial verifier."""
    phases = binary_core_phases(core, min_k)
    result = verify_affine_family(2, phases)
    result["construction"] = {
        "name": "binary_finite_core_family",
        "core": core,
        "minimum_k": min_k,
        "seed_decimal": binary_core_seed(core, min_k),
        "core_certificate": verify_binary_core(core),
        "proof_document": "docs/binary-core-dynamics.md",
        "novelty_claimed": False,
    }
    return result


def block_core(m: int) -> str:
    """Return (001)^m0001, valid for every integer m >= 0."""
    _integer(m, "m")
    return "001" * m + "0001"


def balanced_core(s: int) -> str:
    """Return 01 0^s 10 1^s 01, valid for every integer s >= 2."""
    _integer(s, "s", 2)
    return "01" + "0" * s + "10" + "1" * s + "01"


def adjacent_core(s: int) -> str:
    """Return 01 0^s 10 1^(s-1) 01, valid for every integer s >= 2."""
    _integer(s, "s", 2)
    return "01" + "0" * s + "10" + "1" * (s - 1) + "01"


def classify_binary_cores(max_width: int) -> dict:
    """Exhaustively test cores starting with zero and ending with one.

    Accepted rows are core words, not deduplicated seed or orbit classes.
    Enumeration is exponential in max_width; no claim is made beyond the
    selected width or the particular four-phase sufficient criterion.
    """
    _integer(max_width, "max_width", 2)
    counts = {}
    accepted = []
    tested = 0
    for width in range(2, max_width + 1):
        counts[str(width)] = 0
        for value in range(1, 1 << (width - 1), 2):
            tested += 1
            core = format(value, f"0{width}b")
            certificate = verify_binary_core(core)
            if certificate["status"] == "verified_binary_core":
                counts[str(width)] += 1
                accepted.append({
                    "core": core,
                    "width": width,
                    "first_image_core": certificate["first_image_core"],
                })
    return {
        "status": "exhaustive_finite_binary_core_classification",
        "minimum_width": 2,
        "maximum_width": max_width,
        "domain": "fixed-width cores starting with 0 and ending with 1",
        "criterion": "two applications of the exact core map return 1 W 0",
        "tested_core_count": tested,
        "accepted_core_count": len(accepted),
        "counts_by_width": counts,
        "accepted": accepted,
        "orbit_equivalence_deduplicated": False,
        "proof_document": "docs/binary-core-dynamics.md",
    }
