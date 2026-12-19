"""Independent full-integer checks of finite-middle compatibility controls."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def reverse(value, width):
    assert 0 <= value < 2**width and width >= 0
    return int(format(value, f"0{width}b")[::-1], 2) if width else 0


def direct_step(w, x, y, middle, m):
    old = y*2**(w+m)+middle*2**w+x
    length = 2*w+m
    assert old.bit_length() == length
    reversal = int(bin(old)[2:][::-1], 2)
    new = old+reversal
    delta = new.bit_length()-length
    next_m = m+delta
    mask = 2**w-1
    center = (new >> w) % 2**next_m
    high_boundary = 2**(w+m)
    return {"low": new & mask, "high": new >> (w+next_m),
            "middle": center, "middle_width": next_m,
            "low_carry": ((old & mask)+(reversal & mask))//2**w,
            "high_carry": ((old % high_boundary)+(reversal % high_boundary))//high_boundary,
            "overflow": delta, "inserted_high_bit": center//2**m if delta else 0}, new


def formula_step(w, x, y, middle, m):
    alpha, low = divmod(x+reverse(y, w), 2**w)
    h, remainder = divmod(middle+reverse(middle, m)+alpha, 2**m)
    high_sum = y+reverse(x, w)+h
    delta = int(high_sum >= 2**w)
    e = high_sum % 2 if delta else 0
    return {"low": low, "high": high_sum//2**delta,
            "middle": e*2**m+remainder, "middle_width": m+delta,
            "low_carry": alpha, "high_carry": h, "overflow": delta,
            "inserted_high_bit": e}


def audit_formula(step_function=formula_step):
    cases, empty_cases, signatures = 0, 0, set()
    for w in range(1, 6):
        for x in range(2**w):
            for y in range(2**(w-1), 2**w):
                for m in range(5):
                    for middle in range(2**m):
                        expected, _ = direct_step(w, x, y, middle, m)
                        assert step_function(w, x, y, middle, m) == expected
                        if m == 0:
                            assert expected["low_carry"] == expected["high_carry"]
                            empty_cases += 1
                        signatures.add(tuple(expected[name] for name in ("low_carry", "high_carry", "overflow", "inserted_high_bit")))
                        cases += 1
    return {"cases": cases, "empty_middle_cases": empty_cases,
            "widths": [1, 2, 3, 4, 5], "middle_widths": [0, 1, 2, 3, 4],
            "carry_growth_signatures": [list(row) for row in sorted(signatures)]}


def audit_realization(walk, record, initial_middle, initial_middle_width):
    w = walk["width"]
    x, y = walk["raw_steps"][0]["source"]
    m, middle = initial_middle_width, initial_middle
    number = y*2**(w+m)+middle*2**w+x
    assert record["initial"] == str(number)
    observed_palindromes = []
    for index, expected in enumerate(walk["raw_steps"]):
        assert expected["source"] == [x, y]
        source = {"low": x, "high": y, "middle": middle, "middle_width": m}
        actual, number = direct_step(w, x, y, middle, m)
        if actual["high_carry"] != expected["carry"]:
            assert record["compatible"] is False and len(record["trace"]) == index
            assert record["failure"] == {"raw_step": index, "source": source,
                                         "expected_high_carry": expected["carry"], "actual": actual}
            return {"compatible": False, "failure_step": index,
                    "palindrome_steps_before_failure": observed_palindromes}
        assert [actual["low"], actual["high"]] == expected["target"]
        assert actual["overflow"] == expected["overflow"]
        word = bin(number)[2:]
        pal = word == word[::-1]
        assert record["trace"][index] == {"raw_step": index, "source": source,
                                          "actual": actual, "number": str(number), "palindrome": pal}
        if pal:
            observed_palindromes.append(index+1)
        x, y, middle, m = (actual[name] for name in ("low", "high", "middle", "middle_width"))
    assert record["compatible"] is True and len(record["trace"]) == len(walk["raw_steps"])
    assert record["final_middle"] == middle and record["final_middle_width"] == m
    assert record["final"] == str(number)
    return {"compatible": True, "raw_steps": len(walk["raw_steps"]),
            "palindrome_steps": observed_palindromes}


def audit_resets(rows):
    expected_inputs = [(w, middle, m) for w in (3, 7, 8, 19, 40, 128)
                       for middle, m in ((3, 2), (15, 4))]
    assert [(row["width"], row["middle"], row["middle_width"]) for row in rows] == expected_inputs
    for row, (w, middle, m) in zip(rows, expected_inputs):
        b = 2**w
        states = [[0, 3*b//4-1], [b-3, 3*b//4], [0, 3*b//4], [3, 3*b//4], [6, 3*b//4]]
        walk = {"width": w, "raw_steps": [{"source": states[i], "target": states[i+1],
                                              "carry": h, "overflow": i % 2}
                                             for i, h in enumerate((1, 1, 0, 0))]}
        audit = audit_realization(walk, row["realization"], middle, m)
        assert audit["palindrome_steps"] == ([3] if m == 2 else [])
        centers = [entry["actual"]["middle"] for entry in row["realization"]["trace"]]
        widths = [entry["actual"]["middle_width"] for entry in row["realization"]["trace"]]
        assert centers == ([2, 0, 0, 0] if m == 2 else [14, 6, 18, 27])
        assert widths == [m, m+1, m+1, m+2]
    return {"families": 2, "sample_widths": [3, 7, 8, 19, 40, 128],
            "integer_realizations": len(rows), "raw_steps": 4*len(rows),
            "middle_1111_has_no_palindrome_in_reset_recovery": True,
            "middle_11_has_a_palindrome_at_step_three": True}


def audit_search(walk, records):
    assert [row["middle_width"] for row in records] == list(range(15))
    w = walk["width"]
    assert w == 7
    actual = []
    for m in range(15):
        failures, accepted = Counter(), []
        for initial in range(2**m):
            x, y = walk["raw_steps"][0]["source"]
            middle, length = initial, m
            for index, expected in enumerate(walk["raw_steps"]):
                result, _ = direct_step(w, x, y, middle, length)
                if result["high_carry"] != expected["carry"]:
                    failures[index] += 1
                    break
                assert [result["low"], result["high"]] == expected["target"]
                x, y, middle, length = (result[name] for name in ("low", "high", "middle", "middle_width"))
            else:
                accepted.append(initial)
                break
        actual.append({"middle_width": m, "candidates_checked": initial+1,
                       "complete": initial+1 == 2**m, "accepted_count": len(accepted),
                       "first_accepted": accepted,
                       "first_failure_step_counts": {str(k): v for k, v in sorted(failures.items())}})
    assert actual == records
    assert actual[-1]["first_accepted"] == [1260] and not actual[-1]["complete"]
    return {"minimum_middle_width": 14, "first_middle_value": 1260,
            "complete_shorter_widths": list(range(14)),
            "candidates_checked": sum(row["candidates_checked"] for row in actual)}


def independent_depth(number):
    word = bin(number)[2:]
    low = 0
    while (number >> low & 1) == (6 >> low & 1):
        low += 1
    high = len(word)-len(word[2:].lstrip("0"))
    return {"low_depth": low, "high_depth": high,
            "common_depth": min(low, high, len(word)//2)}


def audit_trajectory(record):
    assert record["seed"] == "201487878" and record["raw_steps"] == 4096
    number, optional, palindromes, pair_states = int(record["seed"]), [], [], []
    for i in range(4096):
        word = bin(number)[2:]
        if i % 2 == 0:
            pair_states.append(number)
        new = number+int(word[::-1], 2)
        new_word = bin(new)[2:]
        if i % 2 == 0:
            optional.append(len(new_word)-len(word))
        if new_word == new_word[::-1]:
            palindromes.append(i+1)
        number = new
    assert record["final"] == str(number) and record["final_bit_length"] == number.bit_length() == 2374
    assert record["palindrome_steps"] == palindromes == []
    assert record["optional_overflow_pair_indices"] == [i for i, bit in enumerate(optional) if bit]
    start = 0
    expected_gaps = [6, 16, 19, 19, 16, 19, 26, 26, 10, 14, 11, 14, 16, 87, 59, 21, 15, 6]
    assert len(record["initial_normalized_segments"]) == len(expected_gaps)
    for row, gap in zip(record["initial_normalized_segments"], expected_gaps):
        following = start+6+gap
        assert optional[start:following] == [1, 0, 1, 0, 1, 1]+[0]*gap
        assert row == {"start_pair": start, "next_start_pair": following, "double_gap": gap,
                       "start": str(pair_states[start]), "next_start": str(pair_states[following]),
                       "start_depth": independent_depth(pair_states[start]),
                       "next_depth": independent_depth(pair_states[following])}
        start = following
    assert start == 508 and optional[508:512] == [1, 0, 1, 1]
    assert record["first_normal_form_failure"] == {"cluster_start_pair": 508, "pair_index": 511,
        "raw_addition_one_based": 1023, "expected_optional_overflow": 0, "actual_optional_overflow": 1}
    equal = next(row for row in record["initial_normalized_segments"] if row["start_pair"] == 12)
    decrease = next(row for row in record["initial_normalized_segments"] if row["start_pair"] == 84)
    assert equal["start_depth"]["common_depth"] == equal["next_depth"]["common_depth"] == 15
    assert decrease["start_depth"]["common_depth"] == 17 and decrease["next_depth"]["common_depth"] == 15
    return {"raw_steps": 4096, "palindromes_found": 0, "complete_initial_normalized_segments": 18,
            "first_normalized_prefix_failure_pair": 511, "equal_depth_return": [12, 34, 15, 15],
            "decreasing_depth_return": [84, 106, 17, 15],
            "scope": "Finite arithmetic counterexamples to per-return monotonicity; eventual monotonicity and infinite nonpalindromicity remain unproved."}


def verify_payload(payload):
    assert payload["schema"] == 1
    frozen_path = ROOT/"results/binary_buffer_return_certificate.json"
    frozen = json.loads(frozen_path.read_text())
    walk = next(row for row in frozen["walks"] if row["width"] == 7 and row["inserted_loops"] == 0)
    first = audit_realization(walk, payload["whole_return"], 1260, 14)
    assert first["compatible"] and first["raw_steps"] == 24 and first["palindrome_steps"] == []
    assert payload["whole_return"]["final"] == "13194577772550"
    assert payload["whole_return"]["final_middle"] == 3423744 and payload["whole_return"]["final_middle_width"] == 30
    second = audit_realization(walk, payload["same_walk_second_application"], 3423744, 30)
    assert second["compatible"] is False and second["failure_step"] == 21
    wider = next(row for row in frozen["walks"] if row["width"] == 8 and row["inserted_loops"] == 0)
    short_results = []
    for record, (pairs, middle, m) in zip(payload["short_history_counterexamples"], ((1, 11, 5), (2, 317, 11))):
        assert (record["previous_shadow_pairs"], record["middle"], record["middle_width"]) == (pairs, middle, m)
        suffix = {"width": 8, "raw_steps": wider["raw_steps"][-(4+2*pairs):-2]}
        result = audit_realization(suffix, record["realization"], middle, m)
        assert result["compatible"]
        short_results.append({"previous_shadow_pairs": pairs, "raw_steps": result["raw_steps"]})
    return {"status": "independent_binary_return_compatibility_validation_passed",
            "exact_middle_formula": audit_formula(), "isolated_resets": audit_resets(payload["isolated_reset_controls"]),
            "whole_return": first, "same_walk_second_application": second,
            "short_history_counterexamples": short_results,
            "minimum_middle_search": audit_search(walk, payload["minimum_middle_search_width_seven"]),
            "actual_trajectory": audit_trajectory(payload["trajectory"]),
            "preliminary_larger_search_replayed": False,
            "scope": "An exact finite-middle equivalence and finite actual realizations. No infinite recurrent trajectory or Lychrel number is certified."}


def main():
    path = ROOT/"results/binary_return_compatibility_certificate.json"
    payload = json.loads(path.read_text())
    for name, digest in payload["source_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest
    result = verify_payload(payload)
    result["source_sha256"] = {"results/binary_return_compatibility_certificate.json": sha256(path.read_bytes()).hexdigest(),
                               "scripts/validate_binary_return_compatibility.py": sha256(Path(__file__).read_bytes()).hexdigest()}
    (ROOT/"results/binary_return_compatibility_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
