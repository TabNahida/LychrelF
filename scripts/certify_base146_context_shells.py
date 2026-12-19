"""Explicit ordinary Lychrel families from the base-146 asymmetric context.

The infinite conclusion is the documented composition of exact context
and shell identities. Finite integer samples audit its implementation.
"""

from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE = 146
REPETITIONS = (0, 1, 2, 5, 20)
SHELL_PARAMETERS = (1, 2, 7)


def value(word):
    result = 0
    for digit in word:
        assert type(digit) is int and 0 <= digit < BASE
        result = BASE * result + digit
    return result


def reverse(number, width):
    result = 0
    for _ in range(width):
        number, digit = divmod(number, BASE)
        result = BASE * result + digit
    assert number == 0
    return result


def check_chain(words):
    for phase, (word, following) in enumerate(zip(words, words[1:])):
        number, width = value(word), len(word)
        target = (number + BASE * reverse(number, width) + BASE - 1 - BASE ** width
                  if phase % 2 == 0 else number + reverse(number, width) + 1)
        assert 0 <= target < BASE ** len(following) and target == value(following)


def core_words(source, pairs, repetitions):
    result = []
    for phase, word in enumerate(source):
        left_digit, right_digit = (BASE - 1, 0) if phase % 2 == 0 else (0, BASE - 1)
        padded = [left_digit] * repetitions + word + [right_digit] * repetitions
        result.append(pairs[phase][0] + padded + pairs[phase][1])
    return result


def shell_words(outer, cores, parameter):
    U, V, P, Q = (outer[key] for key in ("U", "V", "P", "Q"))
    C, Z, F, Y = cores
    k = parameter
    return [U + [145] * k + C + [0] * k + V,
            P + [0] * (k-1) + Z + [145] * (k-1) + Q,
            U + [145] * k + F + [0] * k + V,
            P + [0] * (k-1) + Y + [145] * (k-1) + Q]


def main():
    shell_source = json.loads((ROOT / "results/extended_base_shell_families.json").read_text())
    shell = next(row for row in shell_source["records"] if row["base"] == BASE)
    contexts = json.loads((ROOT / "results/core_contexts.json").read_text())
    context = contexts["contexts"][contexts["base146_additional_context_index"]]
    assert context["base"] == BASE and context["half_width"] == 7
    outer, pairs = shell["outer_digits_most_first"], context["phase_pairs"]
    source = [shell["central_digits_most_first"][name] for name in ("W", "Z", "F_W", "Y")]
    check_chain(source + [[145] + source[0] + [0]])
    u, v, p, t = (value(outer[name]) for name in ("U", "V", "P", "Q"))
    a, D = len(outer["U"]), BASE ** len(outer["U"])
    assert a == 80 and [len(outer[name]) for name in ("U", "V", "P", "Q")] == [80, 79, 80, 80]
    assert p == D + D // BASE - 1 - u
    assert (p-u-1) % BASE == 0 and 0 <= (p-u-1) // BASE < D // BASE
    assert reverse((p-u-1) // BASE, a-1) == v
    assert p == u + 1 + BASE * reverse(v, a-1)
    assert t == v + reverse(u, a)
    assert p + reverse(t, a) + 1 == BASE * (u+1)
    assert reverse(p, a) + reverse(u, a) == D
    core_rows, samples = [], []
    for r in REPETITIONS:
        cores = core_words(source, pairs, r)
        assert len(cores[0]) == 19 + 2*r
        assert cores[0] == context["left"] + [145] * (r+1) + source[0] + [0] * (r+1) + context["right"]
        check_chain(cores + [[145] + cores[0] + [0]])
        core_rows.append({"r": r, "width": len(cores[0]), "phase_words_most_first": cores})
        for k in SHELL_PARAMETERS:
            words = shell_words(outer, cores, k)
            following = shell_words(outer, cores, k+1)[0]
            for word, target in zip(words, words[1:] + [following]):
                assert value(word) + reverse(value(word), len(word)) == value(target)
                assert word[0] != word[-1] and word != word[::-1]
            assert [len(word) for word in words] == [178+2*r+2*k] * 2 + [179+2*r+2*k] * 2
            samples.append({"r": r, "k": k, "phase_words_most_first": words,
                            "successor_seed_most_first": following})
    seed = samples[0]["phase_words_most_first"][0]
    sources = ("scripts/certify_base146_context_shells.py", "results/extended_base_shell_families.json",
               "results/core_contexts.json", "results/core_constructor_obstructions.json.gz")
    report = {
        "status": "explicit_two_parameter_base146_lychrel_family_certified",
        "base": BASE, "proof_document": "docs/base146-context-shell-families.md",
        "sources_sha256": {path: sha256((ROOT / path).read_bytes()).hexdigest() for path in sources},
        "parameter_domains": {"r": "integer >= 0", "k": "integer >= 1", "independent": True},
        "core_width_formula": "19+2r", "seed_width_formula": "178+2r+2k",
        "return_identity": "T_146^4(A(r,k)) = A(r,k+1)",
        "outer_digits_most_first": outer, "outer_values": shell["outer_values"],
        "shortest_source_core_chain": source, "context_phase_pairs": pairs,
        "context_left": context["left"], "context_right": context["right"],
        "outer_equations_verified": 4,
        "nonpalindrome_endpoint_pairs": [[1, 143], [145, 144], [1, 143], [145, 144]],
        "core_samples": core_rows, "samples": samples,
        "sample_parameters": {"r": REPETITIONS, "k": SHELL_PARAMETERS},
        "ordinary_transitions_checked": 4 * len(samples),
        "core_transitions_checked": 4 * len(core_rows),
        "first_seed": {"r": 0, "k": 1, "digit_count": len(seed),
                       "digits_most_first": seed, "decimal_value": str(value(seed))},
        "scope": "All integer r>=0 and k>=1, by the context and compatible-shell identities. Finite samples only audit transcription.",
        "novelty_claimed": False, "distinct_numerical_orbits_claimed": False,
        "decimal_lychrel_claimed": False,
    }
    assert len(seed) == 180
    path = ROOT / "results/base146_context_shell_families.json"
    path.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"first_seed_digits": len(seed), "ordinary_transitions_checked": 4*len(samples),
                      "core_transitions_checked": 4*len(core_rows)}))


if __name__ == "__main__":
    main()
