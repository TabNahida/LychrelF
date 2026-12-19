"""Extract two folded core loops and certify their base-26 shell families.

The all-parameter proof is in docs/base26-core-loops.md. Integer digit
reversal checks the recorded instances independently of the polynomial API.
"""

from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.polynomial_orbits import explore_polynomial_orbit


BASE = 26
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
BLOCKS = {"A": "6E70C9ACP", "B": "6E700JBIPP"}
INITIAL = (7, 13, 1, 0, 0, 1, 1, 1, 1, 0)
LABELS = {
    "A": [(14, 6), (6, 14), (25, 7), (12, 0), (10, 12),
          (9, 9), (12, 10), (0, 12), (7, 25)],
    "B": [(14, 6), (6, 14), (25, 7), (25, 0), (18, 0),
          (11, 19), (19, 11), (0, 18), (0, 25), (7, 25)],
}
U, V = "1N5ELA6C", "D59ME5N"
OUTER_P, Q = "P2KB4FJD", "CJG5AK2O"


def reverse_width(value, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, BASE)
        result = result*BASE + digit
    assert value == 0
    return result


def numeric_reverse(value):
    result = 0
    while value:
        value, digit = divmod(value, BASE)
        result = result*BASE + digit
    return result


def digits(value, width):
    result = []
    for _ in range(width):
        value, digit = divmod(value, BASE)
        result.append(ALPHABET[digit])
    assert value == 0
    return "".join(reversed(result))


def core_maps(word):
    w, ell = int(word, BASE), len(word)
    z = w + BASE*reverse_width(w, ell) + BASE-1-BASE**ell
    assert 0 <= z < BASE**(ell+1)
    f = z + 1 + reverse_width(z, ell+1)
    assert 0 <= f < BASE**(ell+1)
    y = f + BASE*reverse_width(f, ell+1) + BASE-1-BASE**(ell+1)
    assert 0 <= y < BASE**(ell+2)
    g = y + 1 + reverse_width(y, ell+2)
    assert 0 <= g < BASE**(ell+2)
    assert g == (BASE-1)*BASE**(ell+1)+BASE*w
    return tuple(digits(v, width) for v, width in
                 ((z, ell+1), (f, ell+1), (y, ell+2), (g, ell+2)))


def coefficient_report(word):
    w, ell = int(word, BASE), len(word)
    c = BASE**7
    values = ((int(U, BASE)+1)*BASE**ell*c, (w-BASE**ell)*c, int(V, BASE))
    report = explore_polynomial_orbit(BASE, values, max_steps=4, min_k=1)
    assert report["status"] == "verified_polynomial_family"
    assert report["cycle"] == {"start_step": 0, "return_step": 4,
                               "period": 4, "parameter_growth": 1}
    return report


def evaluate(values, q):
    result = Fraction(0)
    for value in values:
        result = result*q + Fraction(value)
    assert result.denominator == 1
    return int(result)


def uniform_block_identities():
    """Prove each one-block family by two coefficients in S_n=(t^n-1)/(t-1)."""
    result = []
    for name, z_block, f_block, y_block in (
        ("A", "6KL6CMIMD", "DGFD0JBIP", "D373CJ54J"),
        ("B", "6KL6PJ54J0", "DGFD0C9ACP", "D373CCMIMD"),
    ):
        width = len(BLOCKS[name])
        t = BASE**width
        patterns = [(BLOCKS[name], "6E7"), (z_block, "6KL6"),
                    (f_block, "DGFD"), (y_block, "D373C")]
        coefficients, reversals = [], []
        for block, tail in patterns:
            assert len(block) == width
            c, h = int(tail, BASE), int(block, BASE)
            rc, rh = reverse_width(c, len(tail)), reverse_width(h, width)
            coefficients.append((c, h*BASE**len(tail)))
            reversals.append((rc, rc*(t-1)+rh))
        comparisons = []
        for step in range(4):
            c, a = coefficients[step]
            rc, ra = reversals[step]
            if step % 2 == 0:
                power = BASE**len(patterns[step][1])
                actual = (c+BASE*rc+BASE-1-power,
                          a+BASE*ra-power*(t-1))
            else:
                actual = (c+rc+1, a+ra)
            expected = (coefficients[step+1] if step < 3 else
                        ((BASE-1)*BASE**4+BASE*coefficients[0][0],
                         (BASE-1)*BASE**4*(t-1)+BASE*coefficients[0][1]))
            assert actual == expected
            comparisons.append({"step": step, "constant": str(actual[0]),
                                "S_n_coefficient": str(actual[1]), "identity_verified": True})
        result.append({"block_symbol": name, "block_width": width,
                       "phase_patterns": [{"block": block, "tail": tail} for block, tail in patterns],
                       "coefficient_identity_checks": comparisons})
    return result


def main():
    source = ROOT/"results/core_return_automata_bases2_36.json"
    row = next(r for r in json.loads(source.read_text())["rows"] if r["base"] == BASE)
    states = {tuple(r["state"]): r for r in row["states"]}
    assert list(INITIAL) in row["initial_states"]
    loops = {}
    for name, labels in LABELS.items():
        current, path = INITIAL, []
        for low, high in labels:
            matches = [e for e in states[current]["edges"]
                       if e["low_w_digit"] == low and e["high_w_digit"] == high
                       and states[tuple(e["target"])]["can_reach_acceptance"]]
            assert len(matches) == 1
            edge = matches[0]
            path.append({"source": list(current), **edge})
            current = tuple(edge["target"])
        assert current == INITIAL
        assert "".join(ALPHABET[e["high_w_digit"]] for e in path) == BLOCKS[name]
        low = "".join(ALPHABET[e["low_w_digit"]] for e in path)
        assert "6E"+low[::-1] == BLOCKS[name]+"6E"
        loops[name] = path
    assert states[tuple(loops["A"][0]["target"])]["odd_center_accepting"]
    assert loops["A"][5]["even_center_accepting"]
    assert states[tuple(loops["B"][5]["target"])]["odd_center_accepting"]

    def accepted_word(symbols):
        assert symbols == symbols[::-1]
        half = len(symbols)//2
        path = [edge for symbol in symbols[:half] for edge in loops[symbol]]
        middle = symbols[half] if len(symbols) % 2 else None
        exit_path = loops[middle][:6] if middle else loops["A"][:1]
        path += exit_path
        low = [INITIAL[0]]+[e["low_w_digit"] for e in path]
        high = [e["high_w_digit"] for e in path]
        if middle == "A":
            assert path[-1]["even_center_accepting"]
            low.pop()
        else:
            assert states[tuple(path[-1]["target"])]["odd_center_accepting"]
        word = "".join(ALPHABET[d] for d in high+low[::-1])
        assert word == "".join(BLOCKS[s] for s in symbols)+"6E7"
        return word

    counts = {"accepted_paths_checked": 0, "core_returns_checked": 0,
              "full_shell_digit_transitions_checked": 0,
              "polynomial_phase_arithmetic_checks": 0}
    selected = ["", "A", "B", "AA", "BB", "AAA", "BBB", "ABA", "BAB", "ABBA", "A"*12, "B"*12]
    arithmetic_only = [symbol*n for symbol in ("A", "B") for n in (4, 7, 25, 100)]
    certificates, samples = [], []
    reference = coefficient_report("6E7")
    reference_positive_invariants = []
    for phase in reference["phases"]:
        a, b, c = map(Fraction, phase["coefficients"])
        if c == int(V, BASE):
            reference_positive_invariants.append(b*b/a)
    for symbols in selected+arithmetic_only:
        word = accepted_word(symbols)
        counts["accepted_paths_checked"] += 1
        z, f, y, g = core_maps(word)
        counts["core_returns_checked"] += 1
        if len(set(symbols)) <= 1:
            kind = symbols[0] if symbols else "A"
            n = len(symbols)
            z_block, f_block, y_block = (("6KL6CMIMD", "DGFD0JBIP", "D373CJ54J")
                                        if kind == "A" else
                                        ("6KL6PJ54J0", "DGFD0C9ACP", "D373CCMIMD"))
            assert z == z_block*n+"6KL6"
            assert f == f_block*n+"DGFD"
            assert y == y_block*n+"D373C"
        for k in (1, 2, 5):
            words = [U+"P"*k+word+"0"*k+V,
                     OUTER_P+"0"*(k-1)+z+"P"*(k-1)+Q,
                     U+"P"*k+f+"0"*k+V,
                     OUTER_P+"0"*(k-1)+y+"P"*(k-1)+Q,
                     U+"P"*(k+1)+word+"0"*(k+1)+V]
            for before, after in zip(words, words[1:]):
                value = int(before, BASE)
                rev = numeric_reverse(value)
                assert value != rev
                assert value+rev == int(after, BASE)
                counts["full_shell_digit_transitions_checked"] += 1
        samples.append({"block_symbols": symbols, "width": len(word),
                        "core_word": word, "direct_return_and_shell_checks": True})
        if symbols not in selected:
            continue
        report = coefficient_report(word)
        a, b, c = map(Fraction, report["phases"][0]["coefficients"])
        invariant = b*b/a
        if symbols:
            assert invariant > max(reference_positive_invariants)
        for extra in (0, 1):
            q = BASE**(report["minimum_parameter"]+extra)
            for phase in report["phases"]:
                value = evaluate(phase["coefficients"], q)
                rev = numeric_reverse(value)
                assert value != rev
                assert rev == evaluate(phase["reverse_coefficients"], q)
                assert value+rev == evaluate(phase["successor_coefficients"], q)
                counts["polynomial_phase_arithmetic_checks"] += 1
        certificates.append({"block_symbols": symbols, "core_word": word,
                             "quadratic_middle_square_over_leading": str(invariant),
                             "reference_rescaled_tail_status": "reference_control" if not symbols else
                             "excluded_by_constant_and_middle_square_over_leading_invariant",
                             "report": report})
    result = {"status": "verified_two_folded_core_loops_and_polynomial_instances",
              "base": BASE, "source_graph": str(source.relative_to(ROOT)),
              "proof_document": "docs/base26-core-loops.md", "initial_state": list(INITIAL),
              "blocks": BLOCKS, "loops": loops,
              "uniform_family_geometric_sum_proofs": uniform_block_identities(),
              "core_language_subset": "Expand any palindrome over block symbols A,B, then append 6E7.",
              "all_parameter_statement": "Every such core W satisfies F_(ell+1)(F_ell(W))=P W 0. With the established shell, T^4(A_k(W))=A_(k+1)(W) for every k>=1.",
              "reference_positive_phase_invariants": list(map(str, reference_positive_invariants)),
              **counts, "polynomial_certificates": certificates, "arithmetic_samples": samples,
              "limitations": ["This is a subset of the complete accepted core language.",
                              "Failure of exact parameter-rescaled tail equivalence does not establish numerical orbit disjointness or mathematical novelty.",
                              "The polynomial verifier may impose a more conservative k bound than the direct shell proof."]}
    target = ROOT/"results/base26_core_loop_families.json"
    target.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({"status": result["status"], **counts,
                      "polynomial_certificates": len(certificates), "blocks": BLOCKS}))


if __name__ == "__main__":
    main()
