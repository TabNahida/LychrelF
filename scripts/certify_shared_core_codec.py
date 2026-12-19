"""Bounded transcription audit of the proved complete composition codec."""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.shared_core_codec import SharedCoreCodec
from validate_shared_core_grammar import compressed_language


def compositions(L, maximum_weight):
    rows = [set() for _ in range(maximum_weight + 1)]
    rows[0].add("")
    for weight in range(1, maximum_weight + 1):
        rows[weight].update("1" + code for code in rows[weight - 1])
        if weight >= L:
            rows[weight].update("L" + code for code in rows[weight - L])
    return rows


def literal_digest(words):
    return sha256(json.dumps(sorted(words), separators=(",", ":")).encode()).hexdigest()


def audit(record, bound):
    codec = SharedCoreCodec(record["base"])
    assert codec.W == tuple(record["minimal_core_W"])
    assert codec.F == tuple(record["raw_image_F"])
    assert codec.barW[0] and codec.barF[0] and codec.barW[0] != codec.barF[0]
    assert codec.W[0] != codec.F[0] and codec.base - 1 not in (codec.W[0], codec.F[0])
    codes = compositions(codec.L, bound - codec.ell)
    grammar = compressed_language(codec.W, codec.F, codec.base, bound)
    counts, digests = [0] * (codec.ell), []
    for weight, row in enumerate(codes):
        words = {codec.encode(code) for code in row}
        assert len(words) == len(row)
        assert words == grammar["T"][codec.ell + weight]
        for code in row:
            word = codec.encode(code)
            assert len(word) == codec.ell + code.count("1") + codec.L * code.count("L")
            assert codec.decode(word) == code
        counts.append(len(words))
        digests.append(literal_digest(words))
    examples = ("", "1", "11", "L", "L1", "LL", "LL1", "L1L",
                "L11L", "LL11", "LLLL", "1L11L1L1L11", "L" * 40)
    example_rows = []
    for code in examples:
        chain = codec.encode_chain(code)
        assert codec.decode(chain[0]) == code
        example_rows.append({"code": code, "width": len(chain[0]),
                             "phase_words": chain})
    return {"base": codec.base, "ell": codec.ell, "L": codec.L,
            "max_width": bound, "cores_checked": sum(counts),
            "width_counts": counts, "word_set_hashes_from_width_ell": digests,
            "examples": example_rows}


def main():
    grammar_path = ROOT / "results/shared_core_grammar.json"
    grammar = json.loads(grammar_path.read_text())
    for path, digest in grammar["sources_sha256"].items():
        assert sha256((ROOT / path).read_bytes()).hexdigest() == digest
    bounds = {26: 40, 1010: 86, 1106: 71}
    rows = [audit(record, bounds[record["base"]]) for record in grammar["rows"]]
    sources = ("results/shared_core_grammar.json", "results/shared_core_grammar_validation.json",
               "results/core_wrappers.json", "results/core_wrapper_validation.json",
               "lychrelf/shared_core_codec.py", "lychrelf/core_wrappers.py",
               "lychrelf/run_core_lifts.py", "scripts/certify_shared_core_codec.py",
               "scripts/validate_shared_core_grammar.py")
    report = {"status": "composition_codec_bounded_transcription_audit_passed",
              "sources_sha256": {path: sha256((ROOT / path).read_bytes()).hexdigest() for path in sources},
              "scope": "The all-width bijection uses the documented exact grammar elimination and unique literal decoder. These are finite word comparisons and examples, not a replacement for that proof.",
              "rows": rows}
    (ROOT / "results/shared_core_codec.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps([{key: row[key] for key in ("base", "max_width", "cores_checked")} for row in rows]))


if __name__ == "__main__":
    main()
