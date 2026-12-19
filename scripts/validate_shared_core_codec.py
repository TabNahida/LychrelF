"""Independent graph-word and integer-arithmetic audit of the codec.

The complete source graph, not the codec's literal grammar, supplies the
words. Integer half-step arithmetic independently checks all four phases.
No codec private arithmetic or code-enumeration helper is imported.
"""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.shared_core_codec import SharedCoreCodec
from validate_shared_core_grammar import graph_language


def integer(word, base):
    value = 0
    for digit in word:
        value = value * base + digit
    return value


def check_chain(chain, base):
    width = len(chain[0])
    assert [len(w) for w in chain] == [width, width + 1, width + 1, width + 2]
    for phase, word in enumerate(chain):
        value, reverse = integer(word, base), integer(word[::-1], base)
        if phase % 2 == 0:
            output = value + base * reverse + base - 1 - base ** len(word)
        else:
            output = value + reverse + 1
        target = chain[phase + 1] if phase < 3 else (base - 1,) + tuple(chain[0]) + (0,)
        assert 0 <= output < base ** len(target)
        assert output == integer(target, base)


def main():
    path = ROOT / "results/shared_core_codec.json"
    certificate = json.loads(path.read_text())
    for source, digest in certificate["sources_sha256"].items():
        assert sha256((ROOT / source).read_bytes()).hexdigest() == digest
    graphs_path = ROOT / "results/shared_core_languages.json.gz"
    graphs = {row["base"]: row for row in json.loads(gzip.decompress(graphs_path.read_bytes()))["rows"]}
    rows = []
    for record in certificate["rows"]:
        codec = SharedCoreCodec(record["base"])
        words = graph_language(graphs[codec.base], record["max_width"])
        seen, recurrence, primitive_counts = set(), [], []
        shifts_checked = transitions = 0
        for width, at_width in enumerate(words):
            expected = int(width == codec.ell)
            expected += recurrence[width - 1] if width else 0
            expected += recurrence[width - codec.L] if width >= codec.L else 0
            recurrence.append(expected)
            assert len(at_width) == expected == record["width_counts"][width]
            if width >= codec.ell:
                digest = sha256(json.dumps(sorted(at_width), separators=(",", ":")).encode()).hexdigest()
                assert digest == record["word_set_hashes_from_width_ell"][width - codec.ell]
            primitives = 0
            for word in at_width:
                code = codec.decode(word)
                assert code not in seen
                seen.add(code)
                assert width == codec.ell + code.count("1") + codec.L * code.count("L")
                chain = codec.encode_chain(code)
                assert chain[0] == word
                check_chain(chain, codec.base)
                assert codec.encode("1" + code) == chain[2]
                transitions += 4
                shifts_checked += 1
                primitives += not code.startswith("1")
            primitive_counts.append(primitives)
        for example in record["examples"]:
            chain = codec.encode_chain(example["code"])
            assert [list(w) for w in chain] == example["phase_words"]
            assert len(chain[0]) == example["width"]
            assert codec.decode(chain[0]) == example["code"]
            check_chain(chain, codec.base)
            transitions += 4
        assert len(seen) == record["cores_checked"]
        assert primitive_counts == [n - (recurrence[i - 1] if i else 0) for i, n in enumerate(recurrence)]
        rows.append({"base": codec.base, "max_width": record["max_width"],
                     "complete_graph_words_checked": len(seen),
                     "integer_half_steps_checked": transitions,
                     "prefix_1_core_images_checked": shifts_checked,
                     "nested_and_boundary_examples": len(record["examples"]),
                     "primitive_width_counts": primitive_counts})
    sources = (path, graphs_path, ROOT / "scripts/validate_shared_core_codec.py",
               ROOT / "scripts/validate_shared_core_grammar.py")
    report = {"status": "independent_graph_comparison_and_integer_phases_verified",
              "sources_sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in sources},
              "scope": "Bounded complete-graph enumeration plus exact integer half-step checks; the all-width theorem is the separate documented grammar/decoding proof.",
              "rows": rows}
    (ROOT / "results/shared_core_codec_validation.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(rows))


if __name__ == "__main__":
    main()
