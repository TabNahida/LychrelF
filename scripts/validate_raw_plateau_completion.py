"""Verify finite raw plateau completion witnesses without an SMT solver.

This validator uses the defining integer F formula, explicit fixed-width
reversal, and an independently reconstructed ordinary carry scan. It never
calls a folded image recognizer or uses the solver's unsatisfiability claims.
"""

from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def value_of(word, base):
    assert word and all(type(digit) is int and 0 <= digit < base for digit in word)
    value = 0
    for digit in reversed(word):
        value = base * value + digit
    return value


def reverse_fixed(value, base, width):
    assert 0 <= value < base ** width
    reverse = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        reverse = reverse * base + digit
    assert value == 0
    return reverse


def fixed_digits(value, base, width):
    assert 0 <= value < base ** width
    digits = []
    for _ in range(width):
        value, digit = divmod(value, base)
        digits.append(digit)
    assert value == 0
    return digits


def raw_image(word, base):
    width, value = len(word), value_of(word, base)
    intermediate = value + base * reverse_fixed(value, base, width) + base - 1 - base ** width
    assert 0 <= intermediate < base ** (width + 1)
    image = intermediate + reverse_fixed(intermediate, base, width + 1) + 1
    assert 0 <= image < base ** (width + 1)
    return fixed_digits(image, base, width + 1)


def validate_witness(witness):
    base, depth = witness["base"], witness["raw_predecessor_depth"]
    chain = witness["chain_least_first"]
    assert type(base) is int and base >= 6 and base % 2 == 0
    assert type(depth) is int and depth > 0 and len(chain) == depth + 1
    width = witness["input_width"]
    assert type(width) is int and width > 0
    for phase, word in enumerate(chain):
        assert len(word) == width + phase and word[0] == 1
        value_of(word, base)
        if phase:
            assert raw_image(chain[phase - 1], base) == word
    word = chain[-1]
    assert len(word) == witness["output_width"]
    compressed = word[1:]
    assert (compressed[0], compressed[-1]) == (base - 4, 1)
    radial = [compressed[i] + compressed[-1-i]
              for i in range((len(compressed) + 1) // 2)]
    decisive = next(i for i in range(1, len(radial)) if radial[i] != base - 1)
    drive = int(radial[decisive] > base - 1)
    assert decisive == witness["decision_depth"]
    if witness["drive_requested"] is not None:
        assert drive == witness["drive_requested"]
    for index, digit in witness["fixed_final_digits"]:
        assert word[index] == digit
    carries = [1]
    middle = []
    for i in range(len(compressed)):
        carry, digit = divmod(compressed[i] + compressed[-1-i] + carries[-1], base)
        middle.append(digit)
        carries.append(carry)
    assert carries[-1] == 0
    assert carries[-2] == drive
    following = raw_image(word, base)
    middle_value = value_of(middle, base)
    compressed_next = middle_value + reverse_fixed(middle_value, base, len(middle))
    assert value_of(following, base) == base * compressed_next + 1
    assert following[0] == 1 and following[1] == base - 5 + drive
    assert following[-1] == 1
    return {"base": base, "raw_predecessor_depth": depth,
            "input_width": width, "output_width": len(word),
            "raw_maps_verified": depth, "radial_sums": radial,
            "first_decisive_inner_depth": decisive, "drive": drive,
            "first_addition_carries": carries,
            "next_word_least_first": following,
            "next_compressed_low_digit": following[1],
            "outer_folded_pairs": [[word[i], word[-1-i]] for i in range(4)]}


def audit_report(report):
    assert report["status"] == "opposite_drive_exact_eleven_predecessor_witnesses_found"
    assert report["base1634_orbit_maps_added"] == 0
    assert report["base1634_existing_orbit_map_cap"] == 8190
    assert report["matching_outer_folded_pairs"] == 4
    for table in ("sources_sha256", "formulas_sha256"):
        for relative, expected in report[table].items():
            assert sha256((ROOT / relative).read_bytes()).hexdigest() == expected
    assert len(report["witnesses"]) == 2
    rows = [validate_witness(witness) for witness in report["witnesses"]]
    first, second = rows
    assert {(r["base"], r["raw_predecessor_depth"], r["output_width"],
             r["first_decisive_inner_depth"]) for r in rows} == {(1634, 11, 19, 3)}
    assert first["outer_folded_pairs"] == second["outer_folded_pairs"]
    assert first["radial_sums"][:3] == second["radial_sums"][:3] == [1631, 1633, 1633]
    assert {row["drive"] for row in rows} == {0, 1}
    assert {row["next_compressed_low_digit"] for row in rows} == {1629, 1630}
    return rows


def main():
    relative = "results/raw_plateau_completion.json"
    report = json.loads((ROOT / relative).read_text())
    rows = audit_report(report)
    bound = [relative, "scripts/validate_raw_plateau_completion.py",
             "docs/raw-plateau-completion.md",
             "results/raw_plateau_completion_exploration.json"]
    result = {"status": "independent_exact_raw_completion_chains_and_window_obstruction_verified",
              "method": "Defining integer F, fixed-width reversal, and direct carry reconstruction; no solver or folded recognizer.",
              "raw_predecessor_maps_verified": sum(row["raw_maps_verified"] for row in rows),
              "additional_witness_output_maps_verified": len(rows),
              "matched_outer_folded_pairs": 4,
              "scope": "Finite P_11 counterexamples; no seed reachability or all-width absence inference.",
              "sources_and_artifacts_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in bound},
              "rows": rows}
    (ROOT/"results/raw_plateau_completion_validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "raw_maps_verified": result["raw_predecessor_maps_verified"],
                      "next_low_digits": [r["next_compressed_low_digit"] for r in rows]}))


if __name__ == "__main__":
    main()
