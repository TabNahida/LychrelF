"""Independent review of universal insertion word tables and their domains.

This does not import the generator. It expands independently transcribed
word tokens by positional sums, rather than the generator's concatenation
recurrence, and compares every table entry as an exact formal polynomial.
"""

from hashlib import sha256
import json
from pathlib import Path

from validate_universal_core_insertions import Encoded, explicit_tables, formal_audit

ROOT = Path(__file__).resolve().parents[1]


def main():
    variables = [Encoded.variable(i) for i in range(10)]
    b, B, w, rw, z, rz, f, rf, y, ry = variables
    atoms = {
        "W": (w, rw, B, (1, 0)),
        "Z": (z, rz, b*B, (1, 1)),
        "F": (f, rf, b*B, (1, 1)),
        "Y": (y, ry, b*b*B, (1, 2)),
        "0": (Encoded({}), Encoded({}), b, (0, 1)),
        "M": (b-1, b-1, b, (0, 1)),
    }
    for name in ("W", "Z", "F", "Y"):
        v, r, power, length = atoms[name]
        atoms["!"+name] = power-1-v, power-1-r, power, length
    # G is expanded to M W 0; H is expanded to 0 Z M.
    words = {
        "I": ["W 0 !F M F 0 !F M W", "Z !Y Y !Y Z",
              "F 0 !W M M W 0 0 !W M F", "Y !Z 0 Z M !Z Y"],
        "II": ["W 0 0 !W M F 0 !W M M W", "Z M !Z Y !Z 0 Z",
               "F 0 !F M W 0 !F M F", "Y !Y Z !Y Y"],
    }
    identities = []
    for kind in ("I", "II"):
        values, reverses, powers = explicit_tables(*variables, kind)
        for phase, text in enumerate(words[kind]):
            segments = [atoms[token] for token in text.split()]
            value = Encoded({})
            reversal = Encoded({})
            for i, (v, r, _, _) in enumerate(segments):
                right_power, left_power = Encoded({0: 1}), Encoded({0: 1})
                for segment in segments[i+1:]:
                    right_power = right_power*segment[2]
                for segment in segments[:i]:
                    left_power = left_power*segment[2]
                value = value+v*right_power
                reversal = reversal+r*left_power
            length = tuple(sum(segment[3][j] for segment in segments) for j in range(2))
            assert length == (5, (7, 8, 8, 9)[phase])
            assert not (value-values[phase]).terms
            assert not (reversal-reverses[phase]).terms
            assert not (b**length[1]*B**length[0]-powers[phase]).terms
            identities.append({"insertion": kind, "phase": phase,
                               "tokens": text, "width_affine_in_source_width": length,
                               "value_and_reversal_identities_verified": True})
    review = {
        "status": "independent_word_domain_and_formal_algebra_review_passed",
        "issues_found": [],
        "formal_value_reversal_identities_checked": 16,
        "formal_width_identities_checked": 8,
        "word_tables": identities,
        "independent_residual_audit": formal_audit(),
        "embedding_review": "The map x_i -> T^(16^i) is injective on every intermediate support because each coordinate degree is tracked conservatively and asserted below 16 at every operation. No radix carries or term collisions can identify distinct multivariate monomials.",
        "domain_review": "All source words and their fixed-width digitwise complements have digits in 0..b-1. Literal concatenations therefore lie in their declared width intervals in every integer base b>=2. The exact identities identify each raw arithmetic result with the next such word, so the intermediate width conditions follow without an unproved inequality. Leading zeros are retained.",
        "scope_review": "This proves preservation of the exact two-core-map return. A core is a fixed-width internal word; the construction alone does not prove that its standalone canonical integer is Lychrel. Ordinary nonpalindromic shells require the separately established shell construction and its hypotheses. No new accepting base or distinct-orbit claim follows.",
        "sources_sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                           for path in (Path(__file__), ROOT/"scripts/validate_universal_core_insertions.py",
                                        ROOT/"scripts/certify_universal_core_insertions.py",
                                        ROOT/"results/universal_core_insertions.json")},
    }
    (ROOT/"results/universal_core_insertion_review.json").write_text(json.dumps(review, indent=2)+"\n")
    print(json.dumps({key: review[key] for key in
                      ("status", "formal_value_reversal_identities_checked", "formal_width_identities_checked")}))


if __name__ == "__main__":
    main()
