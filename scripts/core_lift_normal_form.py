"""Invert universal lift B and compute its unique alternating-power root.

The proof is in docs/core-lift-normal-form.md. Tests here include rejected
source cores, so they check the converse rather than only the known
forward construction. All digit words retain their stated width.
"""

from collections import Counter
import json
from pathlib import Path


def value(word, base):
    result = 0
    for digit in word:
        assert 0 <= digit < base
        result = result * base + digit
    return result


def digits(number, base, width):
    assert 0 <= number < base**width
    result = []
    for _ in range(width):
        number, digit = divmod(number, base)
        result.append(digit)
    return result[::-1]


def reverse_width(number, base, width):
    return value(digits(number, base, width)[::-1], base)


def lift_b(word, base, repetitions):
    assert repetitions >= 0
    block = word + [0, 0] + [base - 1 - d for d in word] + [base - 1] * 2
    return block * repetitions + word


def primitive_word(word):
    """Return the shortest ordinary root with the exact whole-word period."""
    prefix = [0] * len(word)
    for i in range(1, len(word)):
        j = prefix[i - 1]
        while j and word[i] != word[j]:
            j = prefix[j - 1]
        if word[i] == word[j]:
            j += 1
        prefix[i] = j
    period = len(word) - prefix[-1]
    if len(word) % period:
        period = len(word)
    return word[:period]


def normal_form(word, base):
    augmented = word + [0, 0]
    doubled = augmented + [base - 1 - d for d in augmented]
    ordinary_root = primitive_word(doubled)
    exponent = len(doubled) // len(ordinary_root)
    assert exponent % 2 == 1 and len(ordinary_root) % 2 == 0
    half = len(ordinary_root) // 2
    root_augmented = ordinary_root[:half]
    assert ordinary_root[half:] == [base - 1 - d for d in root_augmented]
    assert len(root_augmented) >= 2 and root_augmented[-2:] == [0, 0]
    root = root_augmented[:-2]
    repetitions = (exponent - 1) // 2
    assert lift_b(root, base, repetitions) == word
    return {"primitive_core": root, "odd_alternating_exponent": exponent,
            "lift_repetitions": repetitions}


def core_trace(word, base):
    ell, w = len(word), value(word, base)
    B = base**ell
    trace = {"w": w, "target": (base - 1) * base * B + base * w}
    z = trace["z"] = w + base * value(word[::-1], base) + base - 1 - B
    if not 0 <= z < base * B:
        return {**trace, "status": "first_central_domain_failure"}
    f = trace["f"] = z + 1 + reverse_width(z, base, ell + 1)
    if not 0 <= f < base * B:
        return {**trace, "status": "first_image_domain_failure"}
    y = trace["y"] = f + base * reverse_width(f, base, ell + 1) + base - 1 - base * B
    if not 0 <= y < base**2 * B:
        return {**trace, "status": "second_central_domain_failure"}
    g = trace["g"] = y + 1 + reverse_width(y, base, ell + 2)
    if not 0 <= g < base**2 * B:
        return {**trace, "status": "second_image_domain_failure"}
    return {**trace, "status": "exact_return" if g == trace["target"] else "return_equality_failure"}


def main():
    counts = Counter()
    cases = defects = normal_forms = composition_checks = 0
    examples = []
    for base in range(2, 11):
        for ell in range(4):
            for number in range(base**ell):
                word = digits(number, base, ell)
                source = core_trace(word, base)
                root = normal_form(word, base)
                assert normal_form(root["primitive_core"], base)["odd_alternating_exponent"] == 1
                assert (core_trace(root["primitive_core"], base)["status"] == "exact_return") == (source["status"] == "exact_return")
                B = base**ell
                r = base**4 * B**2
                T = r - base**2 * B
                for n in (1, 2, 3):
                    lifted = lift_b(word, base, n)
                    target = core_trace(lifted, base)
                    assert source["status"] == target["status"]
                    S = (r**n - 1) // (r - 1)
                    a = 1 + T * S
                    assert target["w"] == a * source["w"] + (base**2 * B**2 - B) * S
                    assert target["z"] == a * source["z"] + T * S
                    if "f" in source:
                        assert target["f"] == a * source["f"] + (base**3 * B**2 - base * B) * S
                    if "y" in source:
                        assert target["y"] == a * source["y"] + T * S
                    if "g" in source:
                        assert target["g"] - target["target"] == a * (source["g"] - source["target"])
                        defects += 1
                    lifted_root = normal_form(lifted, base)
                    assert lifted_root["primitive_core"] == root["primitive_core"]
                    assert lifted_root["odd_alternating_exponent"] == (2 * n + 1) * root["odd_alternating_exponent"]
                    normal_forms += 1
                    counts[source["status"]] += 1
                    cases += 1
                # Two successive single-block lifts equal one four-block lift.
                assert lift_b(lift_b(word, base, 1), base, 1) == lift_b(word, base, 4)
                composition_checks += 1
                if source["status"] == "exact_return":
                    examples.append({"base": base, "source_core": word,
                                     "source_normal_form": root,
                                     "one_block_lift": lift_b(word, base, 1)})
    assert all(core_trace([], base)["status"] != "exact_return" for base in range(2, 101))
    report = {"status": "inverse_lift_and_unique_normal_form_checks_passed",
              "proof_document": "docs/core-lift-normal-form.md",
              "bases": list(range(2, 11)), "source_widths": [0, 1, 2, 3],
              "lift_repetitions": [1, 2, 3], "source_words_checked": composition_checks,
              "inverse_and_domain_equivalences_checked": cases,
              "status_counts": dict(counts), "return_defect_scaling_checks": defects,
              "primitive_normal_form_checks": normal_forms,
              "composition_checks": composition_checks, "returning_examples": examples,
              "scope": "Finite implementation audit; the all-base, all-width converse and unique-root theorem use the proof document.",
              "novelty_claimed": False}
    Path("results/core_lift_normal_form.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "returning_examples"}))


if __name__ == "__main__":
    main()
