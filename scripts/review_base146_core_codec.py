"""Review the frozen base146 codec and arbitrary-phase obstruction controls."""

from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.base146_core_codec import Base146CoreCodec, W, F, A, B, ALPHA
from lychrelf.core_wrappers import wrap_core_chains
from lychrelf.run_core_lifts import palindromic_run_lift
from validate_base146_core_codec import check_certificate, image
from validate_core_constructor_obstructions import validate_graph, check_compression


def primitive(word):
    word = tuple(word)
    while len(word) >= 3 and (word[0], word[-1]) == (145, 0):
        word = word[1:-1]
    if word[-1] == 73:
        shifted = image(word)
        assert (shifted[0], shifted[-1]) == (145, 0)
        word = shifted[1:-1]
    assert word[-1] == 37
    return word


def targeted_controls():
    codec = Base146CoreCodec()
    complement = lambda word: tuple(145-digit for digit in word)
    rows = []
    for phase in range(10):
        outer = codec.encode_chain("1" * phase)
        for extension in range(4):
            for kind in ("A", "B"):
                expected = (W + (0,) * (phase + extension + (1 if kind == "A" else 2))
                            + (complement(F) if kind == "A" else complement(W)))
                mixtures = ([(kind, extension)],
                            [(kind, extension), ("B" if kind == "A" else "A", 1),
                             (kind, extension)])
                for symbols in mixtures:
                    root = primitive(palindromic_run_lift(outer, 146, symbols)[0])
                    assert root[:len(expected)] == expected and root[:5] == root[-5:] == W
                    rows.append({"outer_phase": phase, "extension": extension,
                                 "operation": "run", "first_kind": kind,
                                 "blocks": len(symbols), "root_width": len(root)})
                for inner_code in ("", "K", "LK"):
                    output = wrap_core_chains(outer, codec.encode_chain(inner_code), 146,
                                              "I" if kind == "A" else "II", extension)
                    root = primitive(output[0])
                    assert root[:len(expected)] == expected and root[:5] == root[-5:] == W
                    rows.append({"outer_phase": phase, "extension": extension,
                                 "operation": "wrapper", "first_kind": kind,
                                 "inner_code": inner_code, "root_width": len(root)})
    family = []
    for repetitions in range(1, 25):
        word = (W + ((0,) + B) * repetitions + ALPHA
                + ((145,) + A) * repetitions + (145,) + W)
        assert word == codec.encode("L" + "K" * repetitions)
        assert image(image(word)) == (145,) + word + (0,)
        assert [size for size in range(1, len(word)) if word[:size] == word[-size:]] == [5]
        family.append({"m": repetitions, "width": len(word), "sole_proper_border_width": 5})
    return {"constructor_phase_prefix_checks": len(rows), "outer_phases": list(range(10)),
            "extensions": list(range(4)), "inner_codes": ["", "K", "LK"],
            "literal_family_instances_checked": len(family),
            "constructor_rows": rows, "family_rows": family}


def main():
    certificate_path = ROOT / "results/base146_core_codec.json"
    certificate = json.loads(certificate_path.read_text())
    for path, digest in certificate["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == digest
    graph = next(row for row in json.loads(gzip.decompress(
        (ROOT / "results/core_constructor_obstructions.json.gz").read_bytes()))["rows"]
                 if row["base"] == 146)
    graph_checks = {**validate_graph(graph), **check_compression(graph)}
    codec_checks = check_certificate(certificate, graph)
    targeted = targeted_controls()
    sources = ("docs/base146-core-codec.md", "docs/base146-core-codec-review.md",
               "docs/core-constructor-obstructions.md", "lychrelf/base146_core_codec.py",
               "lychrelf/core_wrappers.py", "lychrelf/run_core_lifts.py",
               "scripts/certify_base146_core_codec.py", "scripts/validate_base146_core_codec.py",
               "scripts/validate_core_constructor_obstructions.py", "scripts/review_base146_core_codec.py",
               "results/base146_core_codec.json", "results/core_constructor_obstructions.json.gz")
    report = {"status": "independent_codec_elimination_uniqueness_and_finite_seed_review_passed",
              "required_changes": [],
              "scope": "Conceptual all-width proof review plus separately bounded graph, literal, scalar, and arbitrary-phase prefix controls; no frozen artifact writers invoked.",
              "sources_and_proof_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources},
              "original_graph": graph_checks, "codec": codec_checks, "targeted_controls": targeted}
    (ROOT / "results/base146_core_codec_review.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "constructor_phase_prefix_checks": targeted["constructor_phase_prefix_checks"],
                      "literal_family_instances_checked": targeted["literal_family_instances_checked"]}))


if __name__ == "__main__":
    main()
