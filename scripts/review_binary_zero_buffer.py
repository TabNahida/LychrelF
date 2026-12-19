"""Independent, focused review controls for the binary zero-buffer theorem.

The all-index word calculation sums intervals of set bits, independently of
the owner's run-concatenation implementation. No package or owner routines
are imported. The mathematical coupling and precision proofs are reviewed
in docs/binary-zero-buffer-barrier-review.md; finite controls do not replace
those arguments.
"""

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def rev(n, width):
    result = 0
    for _ in range(width):
        n, bit = divmod(n, 2)
        result = 2*result+bit
    assert n == 0
    return result


def radial(n):
    width = n.bit_length()
    return F(rev(n, width), 2**width)


def step(state):
    x, z = state
    total = radial(x)+radial(z)
    overflow = int(total >= 1)
    target_fraction = total/2**overflow
    width = target_fraction.denominator.bit_length()-1
    assert target_fraction.denominator == 2**width
    return (x+z, rev(target_fraction.numerator, width)), overflow


def poly_add(*polys):
    out = {}
    for poly in polys:
        for power, coefficient in poly.items():
            out[power] = out.get(power, F(0))+coefficient
    return {power: coefficient for power, coefficient in out.items() if coefficient}


def poly_scale(poly, factor, shift=0):
    return {power+shift: factor*coefficient for power, coefficient in poly.items()}


def affine_nonnegative(slope, constant):
    """An affine expression is nonnegative for every integer r>=4."""
    assert slope >= 0 and 4*slope+constant >= 0


def interval_polynomial(intervals):
    """Sum 2**i over disjoint affine bit intervals, allowing empty runs."""
    out, previous_high = {}, None
    for (a, b), (c, d) in intervals:
        affine_nonnegative(a, b)
        affine_nonnegative(c-a, d-b+1)
        if previous_high is not None:
            pa, pb = previous_high
            affine_nonnegative(a-pa, b-pb-1)
        out = poly_add(out, {c: F(2)**(d+1)}, {a: -F(2)**b})
        previous_high = (c, d)
    return out


def reverse_intervals(intervals, width):
    a, b = width
    return [((a-hi[0], b-1-hi[1]), (a-lo[0], b-1-lo[1]))
            for lo, hi in reversed(intervals)]


def check_all_index_algebra(certificate):
    # Each pair (a,b) denotes bit position a*r+b, counted from the low end.
    intervals = {
        "P": [((0, 0), (0, 0)), ((0, 2), (1, -3)),
              ((1, 1), (1, 1)), ((2, -2), (2, -1))],
        "Q": [((0, 0), (0, 1)), ((1, -2), (1, -2)),
              ((1, 2), (2, -3)), ((2, -1), (2, -1))],
        "R": [((0, 0), (0, 0)), ((0, 2), (1, -2)),
              ((1, 0), (1, 0)), ((2, -1), (2, 0))],
        "S": [((0, 0), (0, 1)), ((1, 0), (1, 0)),
              ((1, 2), (2, -2)), ((2, 0), (2, 0))],
    }
    polynomials = {key: interval_polynomial(value) for key, value in intervals.items()}
    for key, poly in polynomials.items():
        expected = {power: F(n, d) for power, n, d
                    in certificate["word_polynomials_in_u"][key]}
        assert poly == expected
    assert reverse_intervals(intervals["P"], (2, 0)) == intervals["Q"]
    assert reverse_intervals(intervals["R"], (2, 1)) == intervals["S"]
    x, z = {2: F(3, 4), 1: F(-3, 4)}, {1: F(3), 0: F(-3)}
    assert polynomials["P"] == poly_add(x, z)
    assert polynomials["Q"] == poly_add(x, poly_scale(z, -1))
    assert polynomials["R"] == poly_add(poly_scale(x, 2), z)
    assert poly_add(polynomials["P"], polynomials["Q"]) == poly_scale(x, 2)
    assert poly_add(polynomials["R"], polynomials["S"]) == {
        power: coefficient*2**power for power, coefficient in x.items()}
    f, following_f = {0: F(3, 4), -1: F(-3, 4)}, {0: F(3, 4), -1: F(-3, 8)}
    p_radial = poly_scale(polynomials["Q"], 1, -2)
    q_radial = poly_scale(polynomials["P"], 1, -2)
    r_radial = poly_scale(polynomials["S"], F(1, 2), -2)
    s_radial = poly_scale(polynomials["R"], F(1, 2), -2)
    assert q_radial == poly_add(f, poly_scale(f, 4, -1))
    assert s_radial == poly_add(f, poly_scale(f, 2, -1))
    assert poly_add(p_radial, q_radial) == poly_scale(f, 2)
    assert poly_add(r_radial, s_radial) == poly_scale(following_f, 2)
    # For t=1/u in (0,1/16], both concave quadratics increase with t.
    # Their derivative minima occur at t=1/16 and are strictly positive.
    assert F(9, 4)-6*F(1, 16) > 0
    assert F(3, 4)-3*F(1, 16) > 0
    maxima = [F(3, 4)+F(9, 4*16)-F(3, 16**2),
              F(3, 4)+F(3, 4*16)-F(3, 2*16**2)]
    assert maxima == [F(225, 256), F(405, 512)]
    assert all(value < 1 for value in maxima)
    assert F(3, 2)-F(3, 2*16) == F(45, 32) > 1
    assert F(3, 2)-F(3, 4*16) == F(93, 64) > 1
    return {"method": "disjoint affine intervals of set bits; exact geometric sums",
            "domain": "every integer r>=4", "word_identities": 4,
            "literal_reversal_identities": 2,
            "sharper_nonoverflow_maxima": list(map(str, maxima)),
            "overflow_minima": ["45/32", "93/64"]}


def check_precision(certificate):
    state, zero_count, guards = (6, 3), 0, []
    rows = []
    for index in range(18):
        target, overflow = step(state)
        rows.append({"step": index, "source": list(state),
                     "overflow": overflow, "target": list(target)})
        if index < 12:
            guards.append(max(n.bit_length() for n in state)+1+zero_count)
            zero_count += 1-overflow
        state = target
    assert rows == certificate["shadow_prefix"]
    assert guards == list(range(4, 16)) and zero_count == 2
    assert state == (48960, 765)
    for j in range(3):
        assert all(max(n.bit_length() for n in row["source"]) == 13+j
                   for row in rows[12+2*j:14+2*j])
    # These controls expose the even-m final-pair guard boundary explicitly.
    boundary_rows = []
    for m in (16, 17, 18, 19, 20, 33, 34, 65):
        q = (m-14)//2
        final_j = q-1
        assert m >= 16+2*final_j
        assert all(m >= 17+2*j for j in range(q-1))
        full_final_guard = m >= 17+2*final_j
        assert full_final_guard == (m % 2 == 1)
        boundary_rows.append({"m": m, "q": q,
                              "full_final_pair_coupling_available": full_final_guard})
    negative_word, state = [], (42, 21)
    for _ in range(4):
        state, overflow = step(state)
        negative_word.append(str(overflow))
    assert "".join(negative_word) == "0111"
    return {"prefix_guards": guards, "prefix_nonoverflows": zero_count,
            "all_index_pair_source_length": "13+j, from U_(8+k) and V_(8+k)",
            "first_step_guard": "m>=16+2j", "second_step_guard": "m>=17+2j",
            "final_second_overflow_reason": "binary endpoint parity, without full coupling",
            "boundary_controls": boundary_rows, "r_three_negative_word": "0111"}


def check_selected_carries():
    cases = 0
    deltas = set()
    for p in (2, 3, 9, 16, 31):
        half = 2**(p-1)
        for x in sorted({0, 1, half//2, half-1}):
            for z in sorted({1, half-1}):
                shadow, delta = step((x, z))
                total = rev(x, p)+rev(z, p)
                assert total % 2 == 0 and x+z < 2**p
                width = p-1+delta
                for incoming in (0, 1):
                    assert int(total+incoming >= 2**p) == delta
                    high = (total+incoming)//2
                    assert rev(high, width) == shadow[1] % 2**width
                    assert (x+z) % 2**width == shadow[0] % 2**width
                    cases += 1
                deltas.add(delta)
    assert deltas == {0, 1}
    assert [int(rev(2, 2)+rev(1, 2)+h >= 4) for h in (0, 1)] == [0, 1]
    assert [rev(rev(0, 3)+rev(1, 3)+h, 3) for h in (0, 1)] == [1, 5]
    return {"widths": [2, 3, 9, 16, 31], "incoming_carry_cases": cases,
            "zero_guard_failure_reproduced": True,
            "nonoverflow_precision_loss_reproduced": True}


def check_integers():
    rows, additions = [], 0
    for m in (16, 17, 18, 19, 20, 33):
        for k in (0, 1, 17, 64):
            middles = sorted({0, 2**k-1, (2**k-1)//3, (2**k-1)*2//3})
            for middle in middles:
                start = (3 << (2*m+k-2))+(middle << m)+6
                number = start
                expected = "110111011111"+"01"*((m-14)//2)
                observed, palindromes = [], []
                for index in range(len(expected)):
                    width = number.bit_length()
                    number += rev(number, width)
                    observed.append(str(number.bit_length()-width))
                    if number == rev(number, number.bit_length()):
                        palindromes.append(index+1)
                assert "".join(observed) == expected
                if k == 0:
                    first = start+rev(start, start.bit_length())
                    assert first == 9*(2**(2*m-3)+1)
                    assert bin(first)[2:] == "1001"+"0"*(2*m-7)+"1001"
                    assert palindromes[0] == 1
                rows.append({"buffer_width": m, "middle_width": k,
                             "middle": str(middle), "overflow_word": expected,
                             "palindrome_steps": palindromes})
                additions += len(expected)
    return {"cases": len(rows), "additions": additions, "rows": rows,
            "scope": "selected controls, including long interiors and boundary widths"}


def check_frozen_records(certificate, validation):
    assert validation["status"] == "independent_zero_buffer_validation_passed"
    assert validation["symbolic"]["all_index_word_identities"] == 4
    assert validation["coupling"]["both_carry_cases"] == 21844
    assert validation["direct_integers"]["integer_cases"] == 882
    rows = certificate["failed_doubled_palindrome_invariant"]["rows"]
    assert [row["width"] for row in rows] == [15, 16, 17, 18, 19]
    for row in rows:
        phase, index, low, high = row["witness"]
        assert (phase, index) == (0, 0)
        z = rev(high, row["width"])
        difference = (low-2*z) % 2**row["width"]
        assert z == row["witness_high_radial"]
        assert difference == row["witness_difference"]
        assert difference % 256 == 0 and (difference//256) % 2 == 1
    return {"saved_invariant_witness_arithmetic_checked": len(rows),
            "full_owner_exhaustive_sweeps_rerun": False,
            "saved_graph_membership_recomputed": False,
            "new_graph_search": False}


def main():
    certificate = json.loads((ROOT/"results/binary_zero_buffer_certificate.json").read_text())
    validation = json.loads((ROOT/"results/binary_zero_buffer_validation.json").read_text())
    prior_bindings = {}
    for payload in (certificate, validation):
        for name, expected in payload["source_sha256"].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected
            prior_bindings[name] = expected
    assert validation["certificate_sha256"] == sha256(
        (ROOT/"results/binary_zero_buffer_certificate.json").read_bytes()).hexdigest()
    result = {
        "schema": 1, "status": "independent_binary_zero_buffer_review_passed",
        "conceptual_findings": "No defect found in the stated conditional theorem.",
        "all_index_algebra": check_all_index_algebra(certificate),
        "precision": check_precision(certificate),
        "selected_carries": check_selected_carries(),
        "selected_integers": check_integers(),
        "frozen_record_controls": check_frozen_records(certificate, validation),
        "existing_source_bindings_checked": len(prior_bindings),
        "scope": "A conditional zero-buffer theorem. Neither growing buffers, full normalized-language exclusion, nor Lychrel existence is proved.",
    }
    names = sorted(set(prior_bindings) | {
        "results/binary_zero_buffer_validation.json",
        "docs/binary-zero-buffer-barrier-review.md",
        "scripts/review_binary_zero_buffer.py"})
    result["source_sha256"] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names}
    output = ROOT/"results/binary_zero_buffer_review.json"
    output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "bound_files": len(names),
                      "integer_controls": result["selected_integers"]["cases"],
                      "output": str(output)}))


if __name__ == "__main__":
    main()
