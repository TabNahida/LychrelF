"""Source-bound conceptual-review controls; never rerun the full breadth audit."""

from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.set_int_max_str_digits(0)

from parametric_core_bases import Domain, starts, transitions as original_transitions
from parametric_core_recurrence import transitions as eliminated_transitions
from validate_parametric_shell_family import verify_family
from review_base2906_independent import number, reverse


def carry_exception_controls():
    legal, exceptional = 0, [0, 0]
    for base in (2, 3, 4, 6, 10, 26):
        for shared in range(2 * base - 1):
            for low, high, next_low, next_high in product((0, 1), repeat=4):
                left = shared + low - base * next_low
                right = shared + next_high - base * high
                if not (0 <= left < base and 0 <= right < base):
                    continue
                legal += 1
                if next_low != high:
                    assert low != high and left + right == base - 1
                    assert (left, right) == ((0, base - 1) if high == 0 else (base - 1, 0))
                    exceptional[high] += 1
    assert all(exceptional)
    return {"bases": [2, 3, 4, 6, 10, 26], "legal_paired_columns": legal,
            "exceptional_cases_by_old_high_bit": exceptional}


def small_symbolic_controls():
    frontier = {(state, Domain()) for state in starts()}
    states, edges = 0, 0
    for _ in range(2):
        following = set()
        for state, domain in frontier:
            old = set(original_transitions(state, domain))
            new = set(eliminated_transitions(state, domain))
            assert old == new
            states += 1
            edges += len(old)
            following.update((row[0], row[1]) for row in old)
        frontier = following
    assert (states, edges, len(frontier)) == (50, 298, 252)
    return {"complete_small_layers_compared": 2, "symbolic_states": states,
            "symbolic_edges": edges, "next_frontier_size": len(frontier),
            "full_width15_reconstruction_repeated": False}


def positive_core_controls(data):
    roots, returns = {}, 0
    for row in data["accepting_paths"]:
        witness = row["integer_witness"]
        base, word = witness["base"], witness["digits_most_first"]
        original, width = number(word, base), len(word)
        current = original
        for length in (width, width + 1):
            middle = current + base * reverse(current, base, length) + base - 1 - base ** length
            assert 0 <= middle < base ** (length + 1)
            current = middle + reverse(middle, base, length + 1) + 1
            assert 0 <= current < base ** (length + 1)
        assert current == (base - 1) * base ** (width + 1) + base * original
        returns += 1
        if (base, width) not in ((27026, 13), (51326, 15)) or base in roots:
            continue
        last = row["symbolic_state_path"][-1]
        a, c, denominator = last["low_digit"]
        p_slope, p_constant = Fraction(a, denominator), Fraction(c, denominator)
        a, c, denominator = last["high_image_digit"]
        t_slope, t_constant = Fraction(a, denominator), Fraction(c, denominator)
        cl, cr, dl, dr, el, er, hl, hr = last["carries"]
        assert cl == cr and dl == dr
        slope = 4 * t_slope - p_slope - 2 * er - hr
        constant = 4 * t_constant - p_constant + 2 * el + hl
        expected_denominator = 16384 if base == 27026 else 65536
        assert slope == Fraction(-1, expected_denominator)
        assert constant == Fraction(base, expected_denominator)
        roots[base] = {"width": width, "slope": str(slope), "constant": str(constant), "isolated_base": base}
    assert returns == 180 and set(roots) == {27026, 51326}
    return {"integer_returns": returns, "new_minimum_core_center_equations": roots}


def main():
    classification_path = "results/parametric_core_layers_width15.json"
    family_path = "results/parametric_discovered_shell_family.json"
    classification = json.loads((ROOT/classification_path).read_text())
    family = json.loads((ROOT/family_path).read_text())
    for artifact in (classification, family):
        for relative, expected in artifact["sources_sha256"].items():
            assert sha256((ROOT/relative).read_bytes()).hexdigest() == expected
    family_checks = verify_family(family)
    f, base, outer = family["family"], 27026, 4497
    U, V, P = (f["outer_digits_most_first"][name] for name in ("U", "V", "P"))
    u, v, p = number(U, base), number(V, base), number(P, base)
    assert p == base ** outer + base ** (outer - 1) - 1 - u
    quotient, remainder = divmod(p - u - 1, base)
    assert remainder == 0 and 0 <= quotient < base ** (outer - 1)
    assert v == reverse(quotient, base, outer - 1)
    sources = ["docs/parametric-core-layers.md", "scripts/parametric_core_recurrence.py",
               "scripts/search_parametric_core_layers.py", "scripts/validate_parametric_shell_family.py",
               "scripts/parametric_core_bases.py", "scripts/validate_parametric_core_layers.py",
               "scripts/review_base2906_independent.py", "docs/core-base-arithmetic.md",
               "docs/parametric-core-base-classification.md", "docs/outer-base-arithmetic.md",
               "docs/parametric-core-layers-review.md", "scripts/review_parametric_core_layers.py",
               classification_path, family_path]
    result = {"status": "conceptual_review_and_bounded_independent_controls_passed",
              "conceptual_defects_found": [], "owner_sources_modified": False,
              "carry_exception_controls": carry_exception_controls(),
              "small_symbolic_controls": small_symbolic_controls(),
              "positive_core_controls": positive_core_controls(classification),
              "literal_family_controls": family_checks,
              "additional_outer_construction_identities": 3,
              "sources_and_artifacts_sha256": {relative: sha256((ROOT/relative).read_bytes()).hexdigest() for relative in sources},
              "scope": "Conceptual proof review and bounded controls. The separate exhaustive old-256 all-layer audit is not duplicated or replaced."}
    (ROOT/"results/parametric_core_layers_review.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({key: result[key] for key in ("status", "small_symbolic_controls", "positive_core_controls", "literal_family_controls")}))


if __name__ == "__main__":
    main()
