"""Independent full-word review of finite-middle compatibility and depth.

The review imports no owner arithmetic. Frozen producer/validator reports
are read as assertions to check, never rewritten.
"""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERTIFICATE = "results/binary_return_compatibility_certificate.json"


def word(value, length):
    assert 0 <= value < 2**length
    return format(value, f"0{length}b") if length else ""


def integer(blocks, width):
    x, y, middle, m = blocks
    text = word(y, width)+word(middle, m)+word(x, width)
    assert text[0] == "1"
    return int(text, 2)


def step(number, width):
    text = bin(number)[2:]
    length = len(text)
    assert length >= 2*width
    reverse = int(text[::-1], 2)
    new = number+reverse
    growth = new.bit_length()-length
    m, next_m = length-2*width, new.bit_length()-2*width
    x = number % 2**width
    y = number >> (length-width)
    middle = (number >> width) % 2**m
    lower_boundary = 2**(length-width)
    actual = {"low": new % 2**width, "high": new >> (new.bit_length()-width),
              "middle": (new >> width) % 2**next_m, "middle_width": next_m,
              "low_carry": (number % 2**width+reverse % 2**width)//2**width,
              "high_carry": (number % lower_boundary+reverse % lower_boundary)//lower_boundary,
              "overflow": growth,
              "inserted_high_bit": (new >> (length-width)) % 2 if growth else 0}
    source = {"low": x, "high": y, "middle": middle, "middle_width": m}
    return new, source, actual


def audit_walk(walk, record, middle, m):
    width = walk["width"]
    x, y = walk["raw_steps"][0]["source"]
    number = integer((x, y, middle, m), width)
    assert str(number) == record["initial"]
    for i, expected in enumerate(walk["raw_steps"]):
        new, source, actual = step(number, width)
        assert [source["low"], source["high"]] == expected["source"]
        if actual["high_carry"] != expected["carry"]:
            assert not record["compatible"] and len(record["trace"]) == i
            assert record["failure"] == {"raw_step": i, "source": source,
                "expected_high_carry": expected["carry"], "actual": actual}
            return {"compatible": False, "failure_step": i, "source_integer": str(number)}
        text = bin(new)[2:]
        assert [actual["low"], actual["high"]] == expected["target"]
        assert actual["overflow"] == expected["overflow"]
        assert record["trace"][i] == {"raw_step": i, "source": source, "actual": actual,
                                     "number": str(new), "palindrome": text == text[::-1]}
        number = new
    assert record["compatible"] and record["final"] == str(number)
    assert actual["middle"] == record["final_middle"]
    assert actual["middle_width"] == record["final_middle_width"]
    return {"compatible": True, "additions": len(walk["raw_steps"]), "final": str(number)}


def search(walk, saved):
    rows, checked = [], 0
    for m in range(15):
        failures, accepted = Counter(), []
        for middle in range(2**m):
            number = integer((*walk["raw_steps"][0]["source"], middle, m), 7)
            checked += 1
            for i, expected in enumerate(walk["raw_steps"]):
                number, source, actual = step(number, 7)
                assert [source["low"], source["high"]] == expected["source"]
                if actual["high_carry"] != expected["carry"]:
                    failures[i] += 1
                    break
                assert [actual["low"], actual["high"]] == expected["target"]
                assert actual["overflow"] == expected["overflow"]
            else:
                accepted.append(middle)
                break
        rows.append({"middle_width": m, "candidates_checked": middle+1,
                     "complete": middle+1 == 2**m, "accepted_count": len(accepted),
                     "first_accepted": accepted,
                     "first_failure_step_counts": {str(k): v for k, v in sorted(failures.items())}})
    assert rows == saved and checked == 17644
    return checked


def resets():
    widths = (4, 5, 6, 9, 15, 31, 63, 129, 257)
    for w in widths:
        b = 2**w
        states = [(0, 3*b//4-1), (b-3, 3*b//4), (0, 3*b//4), (3, 3*b//4), (6, 3*b//4)]
        for middle, m in ((15, 4), (3, 2)):
            number = integer((*states[0], middle, m), w)
            assert bin(number)[2:] != bin(number)[2:][::-1]
            palindromes = []
            for i in range(4):
                number, source, actual = step(number, w)
                assert [source["low"], source["high"]] == list(states[i])
                assert [actual["low"], actual["high"]] == list(states[i+1])
                assert actual["high_carry"] == (1, 1, 0, 0)[i]
                assert actual["low_carry"] == (0, 1, 0, 0)[i]
                assert actual["overflow"] == i % 2 and actual["inserted_high_bit"] == 0
                assert actual["middle_width"] == (m, m+1, m+1, m+2)[i]
                assert actual["middle"] == ((14, 6, 18, 27) if m == 4 else (2, 0, 0, 0))[i]
                text = bin(number)[2:]
                if text == text[::-1]:
                    palindromes.append(i+1)
            assert palindromes == ([] if m == 4 else [3])
    return {"new_exterior_widths": list(widths), "families": 2, "additions": 8*len(widths)}


def literal_depth(number):
    length = number.bit_length()
    matches = [w for w in range(3, length//2+1)
               if number % 2**w == 6 and number >> (length-w) == 3*2**(w-2)]
    return max(matches) if matches else None


def trajectory(record):
    number, states, growth = int(record["seed"]), [], []
    for _ in range(4096):
        states.append(number)
        text = bin(number)[2:]
        following = number+int(text[::-1], 2)
        growth.append(following.bit_length()-number.bit_length())
        number = following
        assert bin(number)[2:] != bin(number)[2:][::-1]
    assert str(number) == record["final"] and number.bit_length() == 2374
    depth_checks = []
    for segment in record["initial_normalized_segments"]:
        start, end = segment["start_pair"], segment["next_start_pair"]
        expected = [1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1]+[0, 1]*segment["double_gap"]
        assert growth[2*start:2*end] == expected
        assert segment["start"] == str(states[2*start])
        assert segment["next_start"] == str(states[2*end])
        for field, depthfield, pair in (("start", "start_depth", start), ("next_start", "next_depth", end)):
            depth = literal_depth(int(segment[field]))
            assert depth == segment[depthfield]["common_depth"] and depth >= 7
            depth_checks.append([pair, depth])
    assert len(record["initial_normalized_segments"]) == 18
    assert all(growth[i] == 1 for i in range(1, 1016, 2))
    assert growth[1016:1024] == [1, 1, 0, 1, 1, 1, 1, 1]
    assert record["first_normal_form_failure"]["raw_addition_one_based"] == 1023
    counterexamples = []
    for first, last, a, b in ((12, 34, 15, 15), (84, 106, 17, 15)):
        assert literal_depth(states[2*first]) == a and literal_depth(states[2*last]) == b
        counterexamples.append({"start_pair": first, "next_pair": last,
                               "start_integer": str(states[2*first]), "next_integer": str(states[2*last]),
                               "start_depth": a, "next_depth": b,
                               "full_overflow_word": "".join(map(str, growth[2*first:2*last]))})
    return {"additions": 4096, "palindromes": 0, "final_bits": 2374,
            "full_normalized_segment_words_checked": 18,
            "mandatory_second_overflows_checked": 508,
            "literal_disjoint_depth_checks": depth_checks,
            "counterexamples": counterexamples,
            "first_normalized_failure_addition": 1023}


def main():
    data = json.loads((ROOT/CERTIFICATE).read_text())
    validator_path = "results/binary_return_compatibility_validation.json"
    validator = json.loads((ROOT/validator_path).read_text())
    bindings = {}
    for report in (data, validator):
        for name, expected in report["source_sha256"].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
            bindings[name] = expected
    previous = json.loads((ROOT/"results/binary_buffer_return_certificate.json").read_text())
    walk = next(w for w in previous["walks"] if w["width"] == 7 and w["inserted_loops"] == 0)
    first = audit_walk(walk, data["whole_return"], 1260, 14)
    second = audit_walk(walk, data["same_walk_second_application"], 3423744, 30)
    assert first["additions"] == 24 and second["failure_step"] == 21
    assert second["source_integer"] == "216997828148650365"
    reset_controls = resets()
    candidates = search(walk, data["minimum_middle_search_width_seven"])
    actual = trajectory(data["trajectory"])
    qualifications = []
    for number in (14, 62):
        bits = bin(number)[2:]
        low = ((number-6) & -(number-6)).bit_length()-1
        high = next((i for i, bit in enumerate(bits[2:], 2) if bit == "1"), len(bits))
        formula = min(low, high, len(bits)//2)
        assert formula == 2 and literal_depth(number) is None
        qualifications.append({"integer": number, "formula_depth": formula,
                               "literal_low_six_disjoint_depth": None})
    result = {"status": "binary_return_compatibility_review_passed_with_shallow_depth_qualification",
              "main_result_defect_found": False,
              "qualification": "The literal low-block-equals-six characterization requires depth >= 3. All actual saved normalized-return endpoints satisfy this.",
              "shallow_depth_examples": qualifications,
              "whole_return": first, "immediate_repeat": second,
              "new_reset_controls": reset_controls, "minimum_search_candidates_replayed": candidates,
              "actual_trajectory": actual,
              "historical_width8_to12_negative_searches_replayed": False,
              "scope": "Exact finite-middle iff and uniform reset reviewed; actual returns and bounded search replayed. No infinite compatibility or Lychrel existence is inferred."}
    for name in (CERTIFICATE, validator_path, "docs/binary-return-compatibility-review.md",
                 "scripts/review_binary_return_compatibility.py", "docs/binary-buffer-return-review.md",
                 "results/binary_buffer_return_review.json"):
        bindings[name] = sha256((ROOT/name).read_bytes()).hexdigest()
    result["source_sha256"] = dict(sorted(bindings.items()))
    path = ROOT/"results/binary_return_compatibility_review.json"
    path.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "bindings": len(bindings),
                      "middle_candidates": candidates, "actual_additions": actual["additions"]}))


if __name__ == "__main__":
    main()
