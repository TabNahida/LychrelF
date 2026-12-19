"""Independent numeric and direct-word checks of the palindromic restriction."""

from collections import Counter
import json
from pathlib import Path

from core_return_automaton import initial_states
from validate_core_return_automaton import direct_return, independent_edges


def odd_center(base, state):
    p, t, cl, cr, dl, dr, el, er, hl, hr = state
    middle, remainder = divmod(p + base * hr - hl, 2)
    return (not remainder and cl == cr and dl == dr and 0 <= middle < base
            and 2 * t + el == middle + base * er)


def numeric_counts(base, max_width):
    frontier = Counter(initial_states(base))
    counts, state_checks, edge_checks = {}, 0, 0
    for depth in range((max_width + 1) // 2):
        width = 2 * depth + 1
        counts[width] = sum(n for state, n in frontier.items() if odd_center(base, state))
        following = Counter()
        even_count = 0
        for state, multiplicity in frontier.items():
            state_checks += 1
            # Filter the independent numeric solver by the actual digit
            # equality, not by the symbolic search's h-carry shortcut.
            for target, low, high, even in independent_edges(base, state):
                edge_checks += 1
                if high != state[0]:
                    continue
                assert target[-2:] == (state[-1], state[-2])
                assert target[-2] != target[-1] and not even
                even_count += multiplicity * even
                following[target] += multiplicity
        if width + 1 <= max_width:
            counts[width + 1] = even_count
        frontier = following
    return counts, state_checks, edge_checks


def main():
    data = json.loads(Path("results/palindromic_core_bases_width21.json").read_text())
    max_width = data["maximum_core_width"]
    samples = sorted(set(range(2, 101)) | {146, 482, 1286, 34706})
    state_checks = edge_checks = direct_words = direct_count_comparisons = 0
    rows = []
    for base in samples:
        counts, states, edges = numeric_counts(base, max_width)
        state_checks += states
        edge_checks += edges
        accepted = any(counts.values())
        assert accepted == (base in data["accepting_bases"])
        if accepted:
            expected = next(r["minimum_palindromic_core_width"] for r in data["witnesses"] if r["base"] == base)
            assert min(width for width, count in counts.items() if count) == expected
        if base <= 8:
            for width in range(1, 8):
                half_width = (width + 1) // 2
                accepted_words = 0
                for value in range(base**half_width):
                    half, number = [], value
                    for _ in range(half_width):
                        number, digit = divmod(number, base)
                        half.append(digit)
                    # Enumerating low-first or high-first halves gives the
                    # same exhaustive set, including every leading-zero word.
                    word = half + (half[:-1] if width % 2 else half)[::-1]
                    number = 0
                    for digit in word:
                        number = number * base + digit
                    accepted_words += direct_return(number, base, width)
                    direct_words += 1
                assert accepted_words == counts[width], (base, width)
                direct_count_comparisons += 1
        rows.append({"base": base, "accepted": accepted,
                     "accepted_counts_by_width": {str(k): v for k, v in sorted(counts.items()) if v}})
    result = {"status": "palindromic_restriction_independent_checks_passed",
              "proof_document": "docs/irreducible-palindromic-core-bases.md",
              "maximum_core_width": max_width, "sampled_bases": samples,
              "numeric_state_layer_checks": state_checks,
              "independent_numeric_edges_checked_before_filtering": edge_checks,
              "direct_palindromic_words_checked": direct_words,
              "direct_count_comparisons": direct_count_comparisons,
              "rows": rows,
              "scope": "Independent finite checks of the restricted generator; the all-base bounded-width conclusion uses symbolic domains and the proof document."}
    Path("results/palindromic_core_base_validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k not in ("sampled_bases", "rows")}))


if __name__ == "__main__":
    main()
