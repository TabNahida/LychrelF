"""Connect a symbolic family certificate to an exact finite seed prefix."""

from .core import digits_from_int, is_palindrome, reverse_add


def certify_block_seed(seed, base, proposal):
    """Bind an exactly certified repeated-word family to a checked seed path."""
    from .blocks import verify_block_family
    from .block_patterns import expand_phase

    certificate = verify_block_family(base, proposal["phases"])
    if certificate["status"] != "verified_symbolic_block_family":
        return certificate
    start = proposal["start_step"]
    if isinstance(start, bool) or not isinstance(start, int) or start < 0:
        raise ValueError("start_step must be a nonnegative integer")
    digits = digits_from_int(seed, base)
    for index in range(start + 1):
        if is_palindrome(digits):
            return {"status": "rejected_seed_prefix", "palindrome_at_step": index}
        if index < start:
            digits = reverse_add(digits, base).result
    if digits != expand_phase(proposal["phases"][0]):
        return {"status": "rejected_seed_prefix", "reason": "entry word does not match"}
    return {**certificate, "status": "proved_by_symbolic_block_family",
            "scope": "seed_and_infinite_block_family", "seed_prefix_verified": True,
            "seed_decimal": seed, "entry_step": start, "base": base}


def certify_seed(seed, base, proposal):
    """Certify a seed only after checking family identities AND its entry path."""
    from .certificates import verify_affine_family

    certificate = verify_affine_family(base, proposal["phases"])
    if certificate["status"] != "verified_symbolic_family":
        return certificate
    start = proposal["start_step"]
    if isinstance(start, bool) or not isinstance(start, int) or start < 0:
        raise ValueError("start_step must be a nonnegative integer")
    digits = digits_from_int(seed, base)
    for index in range(start + 1):
        if is_palindrome(digits):
            return {"status": "rejected_seed_prefix", "palindrome_at_step": index}
        if index < start:
            digits = reverse_add(digits, base).result
    phase = proposal["phases"][0]
    expected = tuple(digit for digit, length in zip(
        phase["digits_most_first"], phase["initial_lengths"])
        for _ in range(length))[::-1]
    if digits != expected:
        return {"status": "rejected_seed_prefix", "reason": "entry word does not match"}
    return {**certificate, "status": "proved_by_symbolic_family",
            "scope": "seed_and_infinite_affine_family",
            "seed_prefix_verified": True, "seed_decimal": seed,
            "entry_step": start, "base": base}
