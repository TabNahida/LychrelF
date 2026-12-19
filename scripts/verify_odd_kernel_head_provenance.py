"""Check exact head carries and uniform early K3/K4 head classifications.

The unbounded statements are proved in the accompanying note. This script
uses literal digits and, separately, complete integer reversal for controls.
It neither imports a stationary inverse-product producer nor replays one.
"""

from hashlib import sha256
from itertools import product
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "results/odd_kernel_head_provenance.json"


def addition(digits, base, initial):
    carries = [initial]
    out = []
    for low, high in zip(digits, reversed(digits)):
        outgoing, digit = divmod(low + high + carries[-1], base)
        out.append(digit)
        carries.append(outgoing)
    return out, carries


def actual_q(digits, base):
    first, first_carries = addition(digits, base, 0)
    if first_carries[-1]:
        return None
    second, second_carries = addition(first, base, 1)
    return second + [second_carries[-1]], first, first_carries, second_carries


def digits_of(value, width, base):
    out = []
    for _ in range(width):
        value, digit = divmod(value, base)
        out.append(digit)
    assert not value
    return out


def integer_q(digits, base):
    width = len(digits)
    value = sum(digit * base**j for j, digit in enumerate(digits))
    reverse = sum(digit * base**j for j, digit in enumerate(reversed(digits)))
    first = value + reverse
    if first >= base**width:
        return None
    remaining, reflected = first, 0
    for _ in range(width):
        remaining, digit = divmod(remaining, base)
        reflected = base * reflected + digit
    assert not remaining
    return digits_of(first + reflected + 1, width + 1, base)


def predicted_head(base, pair, first_high, second_high):
    m = base // 2
    assert pair + first_high < base
    delta = int(pair >= m)
    exceptional = int(pair == m and first_high == 0 and second_high == 0)
    return 2 * pair + first_high + 1 - 2 * m * delta - exceptional


def radial_carry_summary(digits, base, initial):
    """Carry after the full reverse-sum, from an outward-to-center scan."""
    for j in range((len(digits) + 1) // 2):
        pair = digits[j] + digits[-1-j]
        if pair != base - 1:
            return int(pair >= base)
    return initial


def exhaustive_word_controls():
    total = defined = zero_head = 0
    for base, widths in ((3, range(2, 6)), (5, range(2, 5)),
                         (7, range(2, 5)), (19, (2, 3))):
        for width in widths:
            for word in product(range(base), repeat=width):
                ds = list(word)
                total += 1
                for initial in (0, 1):
                    _, carries = addition(ds, base, initial)
                    assert radial_carry_summary(ds, base, initial) == carries[-1]
                result = actual_q(ds, base)
                integer = integer_q(ds, base)
                assert (result is None) == (integer is None)
                if result is None:
                    continue
                output, first, c, d = result
                assert output == integer
                A = ds[0] + ds[-1]
                assert c[1] == 0 and A + c[-2] < base
                assert c[-2] == radial_carry_summary(ds[1:-1], base, 0)
                assert d[-2] == radial_carry_summary(first[1:-1], base, d[1])
                expected = predicted_head(base, A, c[-2], d[-2])
                assert output[0] + output[-1] == expected
                zero_head += expected == 0
                defined += 1
    return {"words": total, "defined_maps": defined,
            "exceptional_zero_head_examples": zero_head,
            "method": "literal carry arrays versus exact whole-integer reversal"}


def k3(m, T):
    b = 2*m+1
    return digits_of(2*T*(b+1)+1, 3, b)


def k4(m, W):
    b = 2*m+1
    delta = int(W > m)
    return digits_of(2*W*(b+1)**2+(2-delta)*b*b+3+delta, 4, b)


def head(ds):
    return ds[0] + ds[-1]


def k3_first_head(m, T):
    s = T % m
    if s <= (m-3)//2:
        return 4*s+3
    if s == (m-1)//2:
        return 1
    return 4*s+4-2*m


def k4_initial_head(m, W):
    if W < m:
        return 2*W+3
    if W == m:
        return 3
    return 2*W+4-2*m


def kernel_controls():
    counts = {"K3": 0, "K4": 0}
    first_head_hits = []
    for m in range(9, 1026, 8):
        b = 2*m+1
        for T in range(1, 2*m, 2):
            source = k3(m, T)
            first = actual_q(source, b)[0]
            assert first == integer_q(source, b)
            assert head(source) != b-3
            assert head(first) == k3_first_head(m, T) != b-3
            second = actual_q(first, b)
            hit = second is not None and head(second[0]) == b-3
            assert hit == (m >= 17 and T == (m-5)//4)
            if hit:
                assert second[0] == [b-3, b-28, b-28, b-4, 0]
                assert second[0][1] + second[0][-2] == 2*b-32 != b+4
                first_head_hits.append((m, T, 2))
            counts["K3"] += 1
        for W in range(1, 2*m-2, 2):
            source = k4(m, W)
            assert head(source) == k4_initial_head(m, W)
            first = actual_q(source, b)[0]
            assert first == integer_q(source, b)
            endpoint = W == 2*m-3
            assert (head(source) == b-3) == endpoint
            assert (head(first) == b-3) == endpoint
            if endpoint:
                assert source == [b-4, b-15, b-4, 1]
                expected_second = 3*b-41 if b in (19, 35) else 2*b-40
                assert source[1]+source[-2] == 2*b-19 != b+4
                assert first[1]+first[-2] == expected_second != b+4
            counts["K4"] += 1
    return {"complete_m_range": "9,17,...,1025", "counts": counts,
            "K3_second_map_head_hits": first_head_hits}


def huge_parameter_controls():
    checks = []
    for m in (1753, 7633, 112345, 786433, 8*10**6+1, 8*10**30+1):
        b = 2*m+1
        T = (m-5)//4
        first = integer_q(k3(m, T), b)
        second = integer_q(first, b)
        assert first == [m-2, 2*m-10, m-3, 0]
        assert second == [b-3, b-28, b-28, b-4, 0]
        source = k4(m, 2*m-3)
        assert source == [b-4, b-15, b-4, 1]
        output = integer_q(source, b)
        assert head(output) == b-3 and output[1]+output[-2] == 2*b-40
        # The free high-carry false-positive family must actually have carry 0.
        source = k3(m, (m-3)//2)
        result = actual_q(source, b)
        assert source == [m-2, m-3, 0]
        assert result[2][-2] == 0 and head(result[0]) == b-4
        checks.append(m)
    return {"m_values": checks, "complete_integer_reconstruction": True}


def main():
    result = {
        "status": "exact_head_provenance_and_early_kernel_classification_checked",
        "word_controls": exhaustive_word_controls(),
        "kernel_controls": kernel_controls(),
        "huge_parameter_controls": huge_parameter_controls(),
        "unbounded_proof_location": "docs/odd-kernel-head-provenance.md",
        "stationary_S0": "b-3", "stationary_S1": "b+4",
        "general_exterior_exclusion_asserted": False,
        "general_return_graph_acyclicity_asserted": False,
        "historical_producers_or_tests_rerun": False,
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    REPORT.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"report": str(REPORT.relative_to(ROOT)),
                      "word_controls": result["word_controls"],
                      "kernel_counts": result["kernel_controls"]["counts"]}))


if __name__ == "__main__":
    main()
