"""A growing nonpalindromic family in every power-of-two base.

For b = 2**r, r >= 1, and k >= 2, start with the most-first word

    A_k = 10 (b-1)**k [b-2,b-1] 0**(k+1),

where powers in the word denote repetition.  It reaches A_(k+1) after
2*r + 2 reverse-and-add steps and every intermediate word is nonpalindromic.
The complete symbolic proof, including the carry-boundary phase, is in
``docs/power-of-two-family.md``.  No mathematical novelty is claimed.

``power_of_two_phases`` constructs canonical affine RLE templates for
k = min_k + m, m >= 0.  Their per-base certificates are independent checks
of the general proof.  A finite list of successful bases would not prove
the universal statement; the documented algebra does so.
"""

from .certificates import verify_affine_family


def _parameters(base: int, k: int) -> int:
    if isinstance(base, bool) or not isinstance(base, int):
        raise TypeError("base must be an integer")
    if base < 2 or base & (base - 1):
        raise ValueError("base must be a power of two at least 2")
    if isinstance(k, bool) or not isinstance(k, int):
        raise TypeError("k must be an integer")
    if k < 2:
        raise ValueError("k must be at least 2")
    return base.bit_length() - 1


def power_of_two_phases(base: int, min_k: int = 2) -> list[dict]:
    """Return one cycle of affine RLE phases with k = min_k + m.

    The order is A, P_1, P_2, ..., P_(b/4), H, D, Q_1, Q_2, ...,
    Q_(b/2).  The P chain is empty in base two.  All variable runs have
    positive initial lengths because min_k >= 2.  Adjacent equal digits
    are merged symbolically, adding both their initial lengths and slopes.
    """
    exponent = _parameters(base, min_k)
    phases = []

    def fixed(*digits):
        return [(digit, 1, 0) for digit in digits]

    def variable(digit, offset):
        return [(digit, min_k + offset, 1)]

    def append(label, runs):
        merged = []
        for digit, initial, growth in runs:
            if merged and merged[-1][0] == digit:
                previous = merged[-1]
                merged[-1] = (digit, previous[1] + initial, previous[2] + growth)
            else:
                merged.append((digit, initial, growth))
        phases.append({
            "phase": len(phases),
            "label": label,
            "digits_most_first": [digit for digit, _, _ in merged],
            "initial_lengths": [initial for _, initial, _ in merged],
            "growth_per_cycle": [growth for _, _, growth in merged],
        })

    append("A", fixed(1, 0) + variable(base - 1, 0)
           + fixed(base - 2, base - 1) + variable(0, 1))
    for power in range(exponent - 1):
        t = 1 << power
        append(f"P_{t}", fixed(t, t) + variable(0, -1)
               + fixed(base - t, base - 1 - 2 * t, base - 1 - t)
               + variable(base - 1, -1) + fixed(t - 1, t))
    half = base // 2
    append("H", fixed(half, half) + variable(0, -1)
           + fixed(half - 1, base - 1, half - 1)
           + variable(base - 1, -1) + fixed(half - 1, half))
    append("D", fixed(1, 0) + variable(base - 1, 1)
           + fixed(base - 2, base - 1) + variable(0, 1))
    for power in range(exponent):
        t = 1 << power
        append(f"Q_{t}", fixed(t, t) + variable(0, -1)
               + fixed(base - t, *([base - 1 - t] * 3))
               + variable(base - 1, -1) + fixed(t - 1, t))
    return phases


def power_of_two_seed(base: int, k: int = 2) -> int:
    """Return the exact integer A_k = (b+1)*(b**3*q**2 - b*q), q=b**k."""
    _parameters(base, k)
    q = base**k
    return (base + 1) * (base**3 * q * q - base * q)


def power_of_two_family(base: int, k: int = 2) -> tuple[tuple[int, ...], ...]:
    """Expand one complete cycle as canonical least-significant-first digits."""
    phases = power_of_two_phases(base, k)
    words = []
    for phase in phases:
        most_first = tuple(digit for digit, count in zip(
            phase["digits_most_first"], phase["initial_lengths"])
            for _ in range(count))
        words.append(most_first[::-1])
    return tuple(words)


def verify_power_of_two_family(base: int, min_k: int = 2) -> dict:
    """Generate and independently certify the family for one specified base.

    The result remains a family-only certificate: it does not claim to
    check a different seed's entry path.  The supplied A_(min_k) is the
    value of the first phase at parameter zero by construction.
    """
    exponent = _parameters(base, min_k)
    phases = power_of_two_phases(base, min_k)
    certificate = verify_affine_family(base, phases)
    certificate["construction"] = {
        "name": "power_of_two_growing_family",
        "base_exponent": exponent,
        "minimum_k": min_k,
        "expected_period": 2 * exponent + 2,
        "seed_decimal": power_of_two_seed(base, min_k),
        "parameter_identity": "k = minimum_k + m",
        "phase_labels": [phase["label"] for phase in phases],
        "proof_document": "docs/power-of-two-family.md",
        "novelty_claimed": False,
    }
    return certificate
