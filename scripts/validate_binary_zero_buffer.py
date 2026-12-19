"""Independent word, carry, and integer checks for the zero-buffer barrier.

No producer or package arithmetic is imported. Symbolic run-word identities
are checked as Laurent polynomials; finite sampling is only an extra control.
"""

from fractions import Fraction as F
from hashlib import sha256
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def rev(value, width):
    assert type(value) is int and type(width) is int
    assert width >= 0 and 0 <= value < 2**width
    return int(format(value, f"0{width}b")[::-1], 2) if width else 0


def radial(value):
    bits = bin(value)[2:][::-1]
    return sum((F(int(bit), 2**(i+1)) for i, bit in enumerate(bits)), F(0))


def independent_step(source):
    x, z = source
    total = radial(x)+radial(z)
    overflow = int(total >= 1)
    fraction = total/2**overflow
    assert fraction.denominator & (fraction.denominator-1) == 0
    width = fraction.denominator.bit_length()-1
    return [x+z, rev(fraction.numerator, width)], overflow


def check_orbit(rows, initial):
    state = list(initial)
    for i, row in enumerate(rows):
        target, overflow = independent_step(state)
        assert row == {"step": i, "source": state, "overflow": overflow, "target": target}
        state = target
    return state


def clean(poly):
    return {power: F(value) for power, value in poly.items() if value}


def add(*polys):
    result = {}
    for poly in polys:
        for power, value in poly.items():
            result[power] = result.get(power, F(0))+value
    return clean(result)


def scale(poly, coefficient, shift=0):
    return clean({power+shift: coefficient*value for power, value in poly.items()})


def word_polynomial(runs):
    result, length = {}, [0, 0]
    for bit, slope, constant in runs:
        assert bit in (0, 1) and slope >= 0 and 4*slope+constant >= 0
        multiplier = F(2)**constant
        result = scale(result, multiplier, slope)
        if bit:
            result = add(result, {slope: multiplier}, {0: -1})
        length[0] += slope
        length[1] += constant
    return result, length


def bounds(poly):
    """Coefficient bounds for u>=16, using 0<u**(-k)<=16**(-k)."""
    assert all(power <= 0 for power in poly)
    lower = upper = poly.get(0, F(0))
    for power, coefficient in poly.items():
        if power < 0 and coefficient < 0:
            lower += coefficient*F(16)**power
        elif power < 0 and coefficient > 0:
            upper += coefficient*F(16)**power
    return lower, upper


def check_symbolic(payload):
    assert payload["family_minimum_index"] == 4
    words = payload["symbolic_words"]
    assert set(words) == {"P", "Q", "R", "S"}
    polys = {}
    for name, runs in words.items():
        poly, length = word_polynomial(runs)
        terms = payload["word_polynomials_in_u"][name]
        declared = {power: F(numerator, denominator) for power, numerator, denominator in terms}
        assert len(declared) == len(terms) and poly == clean(declared)
        assert length == ([2, 0] if name in ("P", "Q") else [2, 1])
        assert runs[0][0] == runs[-1][0] == 1
        polys[name] = poly
    assert word_polynomial(list(reversed(words["P"])))[0] == polys["Q"]
    assert word_polynomial(list(reversed(words["R"])))[0] == polys["S"]
    x, z = {2: F(3, 4), 1: F(-3, 4)}, {1: F(3), 0: F(-3)}
    assert polys["P"] == add(x, z)
    assert polys["Q"] == add(x, scale(z, -1))
    assert polys["R"] == add(scale(x, 2), z)
    assert add(polys["P"], polys["Q"]) == scale(x, 2)
    next_x = {power: coefficient*2**power for power, coefficient in x.items()}
    assert add(polys["R"], polys["S"]) == next_x
    # The reversed-word quotient gives the radial fraction exactly.
    fp, fq = scale(polys["Q"], 1, -2), scale(polys["P"], 1, -2)
    fr, fs = scale(polys["S"], F(1, 2), -2), scale(polys["R"], F(1, 2), -2)
    f = {0: F(3, 4), -1: F(-3, 4)}
    f_next = {0: F(3, 4), -1: F(-3, 8)}
    z_runs = [[1, 0, 1], [0, 0, 1], [1, 1, -2], [0, 0, 1], [1, 0, 1]]
    assert word_polynomial(z_runs) == (z, [1, 2])
    assert scale(word_polynomial(list(reversed(z_runs)))[0], F(1, 4), -1) == f
    first_total = add(scale(f, 4, -1), f)
    third_total = add(scale(f, 2, -1), f)
    assert first_total == fq and third_total == fs
    assert add(fp, fq) == scale(f, 2)
    assert add(fr, fs) == scale(f_next, 2)
    totals = [first_total, add(fp, fq), third_total, add(fr, fs)]
    inequalities = [bounds(poly) for poly in totals]
    assert inequalities[0][1] < 1 and inequalities[2][1] < 1
    assert inequalities[1][0] >= 1 and inequalities[3][0] >= 1
    return {"all_index_word_identities": 4, "symbolic_domain": "r>=4; u=2^r>=16",
            "raw_overflow_pattern": "0101",
            "nonoverflow_upper_bounds": [str(inequalities[i][1]) for i in (0, 2)],
            "overflow_lower_bounds": [str(inequalities[i][0]) for i in (1, 3)]}


def check_samples(payload):
    indices = list(range(4, 65))+[128, 256, 512]
    assert [row["index"] for row in payload["family_samples"]] == indices
    for sample in payload["family_samples"]:
        r = sample["index"]
        high_word = "10"+"1"*(r-2)+"01"
        state = [int(high_word+"0"*(r-2), 2), int(high_word, 2)]
        assert sample["U"] == state
        assert sample["V"] == [state[0]*2, state[1]]
        for name, runs in payload["symbolic_words"].items():
            word = "".join(str(bit)*(a*r+b) for bit, a, b in runs)
            value = int(word, 2)
            assert sample["intermediates"][name] == value
            fraction = radial(value)
            assert sample["radial_values"][name] == [fraction.numerator, fraction.denominator]
        target = check_orbit(sample["orbit"], state)
        next_word = "10"+"1"*(r-1)+"01"
        assert target == [int(next_word+"0"*(r-1), 2), int(next_word, 2)]
        assert [row["overflow"] for row in sample["orbit"]] == [0, 1, 0, 1]
    negative = payload["index_three_negative_control"]
    check_orbit(negative, [42, 21])
    assert [row["overflow"] for row in negative] == [0, 1, 1, 1]
    return {"family_samples": len(indices), "index_three_extension_refuted": True}


def check_coupling():
    cases = 0
    for width in range(2, 9):
        modulus = 2**width
        for x in range(modulus//2):
            for z in range(1, modulus//2, 2):
                target, expected = independent_step([x, z])
                s = rev(x, width)+rev(z, width)
                assert s % 2 == 0 and x+z < modulus
                common_width = width-1+expected
                for carry in (0, 1):
                    overflow = int(s+carry >= modulus)
                    assert overflow == expected
                    high = (s+carry)//2**overflow
                    if not overflow:
                        high //= 2
                    assert (x+z) % 2**common_width == target[0] % 2**common_width
                    assert rev(high, common_width) == target[1] % 2**common_width
                    cases += 1
    # Removing the zero guard can make the overflow depend on the middle carry.
    assert [int(rev(2, 2)+rev(1, 2)+h >= 4) for h in (0, 1)] == [0, 1]
    # A nonoverflow does lose one guaranteed high bit even with both zero guards.
    assert [rev(rev(0, 3)+rev(1, 3)+h, 3) for h in (0, 1)] == [1, 5]
    return {"widths": list(range(2, 9)), "both_carry_cases": cases,
            "zero_guard_necessity_control": {"width": 2, "low": 2, "high_radial": 1,
                                             "overflows_by_carry": [0, 1]},
            "nonoverflow_precision_loss_control": {"width": 3, "low": 0, "high_radial": 1,
                                                     "high_targets_by_carry": [1, 5]}}


def check_precision(payload):
    rows = payload["shadow_prefix"]
    assert len(rows) == 18
    assert check_orbit(rows, [6, 3]) == [48960, 765]
    assert "".join(str(row["overflow"]) for row in rows) == "110111011111010101"
    zero_count, guards = 0, []
    for row in rows[:12]:
        bit_length = max(value.bit_length() for value in row["source"])
        guards.append(bit_length+1+zero_count)
        zero_count += 1-row["overflow"]
    assert max(guards) == 15 and zero_count == 2
    for j in range(3):
        pair = rows[12+2*j:14+2*j]
        assert max(value.bit_length() for value in pair[0]["source"]) == 13+j
        assert max(value.bit_length() for value in pair[1]["source"]) == 13+j
        assert [row["overflow"] for row in pair] == [0, 1]
    assert payload["buffer_theorem"] == {"minimum_width": 16, "gap_floor": "(m-14)//2",
                                         "pair_prefix": "DADADD", "forced_suffix": "A^gap_floor"}
    return {"finite_prefix_guard_requirements": guards, "prefix_nonoverflows": zero_count,
            "ordinary_pair_boundary_bit_length": "13+j",
            "first_step_guard": "m>=16+2j", "complete_pair_guard": "m>=17+2j",
            "final_pair_second_overflow": "forced by binary parity"}


def check_direct(payload):
    expected_inputs = []
    for m in (16, 17, 18, 24, 40, 80):
        for k in range(11):
            values = range(2**k) if k <= 6 else sorted({0, 1, 2**k//3, 2**(k-1), 2**k-1})
            expected_inputs.extend((m, k, middle) for middle in values)
    rows = payload["direct_integer_controls"]
    assert [(row["buffer_width"], row["middle_width"], row["middle"]) for row in rows] == expected_inputs
    palindrome_cases, additions = 0, 0
    for row, (m, k, middle) in zip(rows, expected_inputs):
        middle_word = format(middle, f"0{k}b") if k else ""
        word = "11"+"0"*(m-2)+middle_word+"0"*(m-3)+"110"
        number = int(word, 2)
        assert str(number) == row["start"] and len(word) == 2*m+k
        q = (m-14)//2
        expected_word = "110111011111"+"01"*q
        overflows, palindromes = [], []
        for i in range(len(expected_word)):
            before = bin(number)[2:]
            number += int(before[::-1], 2)
            after = bin(number)[2:]
            overflows.append(str(len(after)-len(before)))
            if after == after[::-1]:
                palindromes.append(i+1)
        assert "".join(overflows) == row["overflow_word"] == expected_word
        assert palindromes == row["palindrome_steps"]
        palindrome_cases += bool(palindromes)
        additions += len(expected_word)
        if k == 0:
            assert palindromes[0] == 1
            witness = int(word, 2)+int(word[::-1], 2)
            assert witness == 9*(2**(2*m-3)+1)
    return {"integer_cases": len(rows), "additions_checked": additions,
            "cases_with_a_palindrome_in_the_checked_window": palindrome_cases,
            "empty_middle_hits_palindrome_at_step_one": True}


def check_failed_invariant(payload):
    record = payload["failed_doubled_palindrome_invariant"]
    data = json.loads(gzip.decompress((ROOT/"results/binary_three_cluster_product_probe.json.gz").read_bytes()))
    expected_rows = []
    for layer in data["layers"]:
        w = layer["width"]
        if w < 15:
            continue
        states = [layer["states"][i] for i in layer["retained_indices"]
                  if layer["states"][i][:2] == [0, 0]]
        bad = []
        for state in states:
            z = rev(state[3], w)
            residue = (state[2]-2*z) % 2**w
            if residue:
                v, n = 0, residue
                while n % 2 == 0:
                    v, n = v+1, n//2
                bad.append((v, state, z, residue))
        valuation, witness, z, difference = min(bad)
        expected_rows.append({"width": w, "phase_zero_states": len(states),
                              "exact_congruence_states": len(states)-len(bad),
                              "minimum_nonzero_valuation": valuation, "witness": witness,
                              "witness_high_radial": z, "witness_difference": difference})
    assert record["rows"] == expected_rows
    assert [row["minimum_nonzero_valuation"] for row in expected_rows] == [8]*5
    return {"saved_widths": [row["width"] for row in expected_rows],
            "minimum_nonzero_valuations": [8]*5,
            "finite_graph_counterexamples_checked": 5}


def verify_payload(payload):
    assert payload["schema"] == 1
    return {"status": "independent_zero_buffer_validation_passed",
            "symbolic": check_symbolic(payload), "samples": check_samples(payload),
            "coupling": check_coupling(), "precision": check_precision(payload),
            "direct_integers": check_direct(payload), "failed_invariant": check_failed_invariant(payload),
            "scope": "All-r algebra and an all-width conditional barrier, with bounded controls. No claim that recurrent starts must acquire arbitrarily deep zero buffers."}


def main():
    path = ROOT/"results/binary_zero_buffer_certificate.json"
    payload = json.loads(path.read_text())
    for relative, expected in payload["source_sha256"].items():
        assert sha256((ROOT/relative).read_bytes()).hexdigest() == expected
    result = verify_payload(payload)
    result["certificate_sha256"] = sha256(path.read_bytes()).hexdigest()
    result["validator_sha256"] = sha256(Path(__file__).read_bytes()).hexdigest()
    result["source_sha256"] = {"results/binary_zero_buffer_certificate.json": result["certificate_sha256"],
                               "scripts/validate_binary_zero_buffer.py": result["validator_sha256"]}
    (ROOT/"results/binary_zero_buffer_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
