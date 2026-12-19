"""Certify the three-symbol codec and record the failed K-only extension."""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.base146_core_codec import Base146CoreCodec, WEIGHTS


def codes_by_weight(bound):
    rows = [[""]] + [[] for _ in range(bound)]
    for weight in range(1, bound+1):
        rows[weight] = [symbol+tail for symbol, amount in WEIGHTS.items() if weight >= amount
                        for tail in rows[weight-amount]]
    return rows


def naive_allowed(code):
    """Old fixed-source leaves/wrappers with K allowed only on actual cores."""
    state = "T"
    for symbol in code:
        if symbol == "K" and state != "T":
            return False
        if symbol == "L":
            state = "E" if state == "T" else "T"
        elif symbol == "1" and state != "T":
            state = "R" if state == "E" else "E"
    return True


def word_digest(words):
    return sha256(json.dumps(sorted(words), separators=(",", ":")).encode()).hexdigest()


def main():
    bound, codec = 50, Base146CoreCodec()
    codes = codes_by_weight(bound-5)
    states, naive_counts, first_missing = {}, [], None
    for state, offset in (("T", 5), ("E", 7), ("R", 6)):
        counts, hashes = [], []
        for width in range(bound+1):
            at_weight = codes[width-offset] if width >= offset else []
            words = [codec.encode(code) if state == "T" else codec.encode_auxiliary(code, state)
                     for code in at_weight]
            assert len(set(words)) == len(words) and all(len(word) == width for word in words)
            for code, word in zip(at_weight, words):
                decoded = codec.decode(word) if state == "T" else codec.decode_auxiliary(word, state)
                assert decoded == code
            counts.append(len(words))
            hashes.append(word_digest(words))
            if state == "T":
                allowed = [code for code in at_weight if naive_allowed(code)]
                naive_counts.append(len(allowed))
                if first_missing is None and len(allowed) != len(words):
                    first_missing = {"width": width, "complete_count": len(words), "naive_count": len(allowed),
                                     "missing": [{"code": code, "word": codec.encode(code)}
                                                 for code in at_weight if not naive_allowed(code)]}
        states[state] = {"minimum_width": offset, "width_counts": counts,
                         "word_set_sha256": hashes, "words_checked": sum(counts)}
    assert first_missing["width"] == 32 and [row["code"] for row in first_missing["missing"]] == ["LK"]
    examples = []
    for code in ("", "1", "L", "K", "LK", "L1K", "LKL", "L1KL1K", "1K11LK1LL1KK",
                 "LK"*12, "L1K"*9, "1"*60+"LKKL1K"):
        chain = codec.encode_chain(code)
        examples.append({"code": code, "width": len(chain[0]), "phase_words": chain})
    obstruction_family = []
    for m in range(1, 11):
        word = codec.encode("L"+"K"*m)
        borders = [n for n in range(1, len(word)) if word[:n] == word[-n:]]
        assert borders == [5] and word[5:7] == (0, 72)
        obstruction_family.append({"m": m, "code": "L"+"K"*m, "word": word,
                                   "width": len(word), "proper_border_lengths": borders})
    sources = ("lychrelf/base146_core_codec.py", "scripts/certify_base146_core_codec.py",
               "results/core_constructor_obstructions.json.gz", "results/core_constructor_obstruction_validation.json",
               "results/core_contexts.json", "lychrelf/core_wrappers.py", "lychrelf/run_core_lifts.py")
    report = {"status": "complete_base146_three_symbol_literal_codec_certified",
              "base": 146, "alphabet_weights": WEIGHTS, "maximum_word_width": bound,
              "proof_document": "docs/base146-core-codec.md",
              "sources_sha256": {source: sha256((ROOT/source).read_bytes()).hexdigest() for source in sources},
              "states": states, "naive_counts": naive_counts,
              "first_K_only_extension_obstruction": first_missing,
              "infinite_obstruction_family_samples": obstruction_family, "examples": examples,
              "all_width_claim": "Exact three-language elimination of the complete carry grammar and unique literal decoding, not counts alone.",
              "limits": "Auxiliary E and R words need not themselves return. This does not classify all base146 Lychrel numbers or establish a decimal result.",
              "novelty_claimed": False}
    (ROOT/"results/base146_core_codec.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"word_counts": {state: data["words_checked"] for state, data in states.items()},
                      "first_K_only_gap": first_missing["width"], "nested_examples": len(examples)}))


if __name__ == "__main__":
    main()
