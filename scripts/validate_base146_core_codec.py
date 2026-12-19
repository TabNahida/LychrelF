"""Compare the codec to complete original carry-state languages independently."""

from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.base146_core_codec import Base146CoreCodec
from validate_core_constructor_obstructions import validate_graph, check_compression


def integer(word):
    return sum(d*146**i for i, d in enumerate(reversed(word)))


def digits(value, width):
    assert 0 <= value < 146**width
    result = []
    for _ in range(width):
        value, digit = divmod(value, 146)
        result.append(digit)
    return tuple(reversed(result))


def half_step(word, raw):
    value, rev, width = integer(word), integer(word[::-1]), len(word)
    return digits(value+146*rev+145-146**width if raw else value+rev+1, width+int(raw))


def image(word):
    return half_step(half_step(word, True), False)


def original_graph_languages(row, bound):
    states = row["states"]
    useful = {i for i, state in enumerate(states) if state["useful"]}
    inner = {i: [set() for _ in range(bound+1)] for i in useful}
    whole = [set() for _ in range(bound+1)]
    for width in range(bound+1):
        for i in useful:
            if width == 0 and states[i]["odd"]:
                inner[i][width].add(())
            for target, low, high, even in states[i]["edges"]:
                if width == 1 and even:
                    inner[i][width].add((high,))
                if width >= 2 and target in useful:
                    inner[i][width].update((high,)+word+(low,) for word in inner[target][width-2])
        if width:
            for i in row["initial_states"]:
                if i in useful:
                    whole[width].update(word+(states[i]["state"][0],) for word in inner[i][width-1])
    roles = row["compressed_grammar"]["roles"]
    return {"T": whole, "E": inner[roles["E"]], "R": inner[roles["R"]]}


def old_operations_plus_K(bound):
    """Exact bounded least closure under the displayed fixed-source constructors."""
    W, F = (36, 10, 92, 9, 37), (72, 92, 59, 58, 91, 73)
    A, B = (36, 82, 112, 49, 55, 72), (72, 55, 50, 111, 81, 37)
    barW, barF = tuple(145-d for d in W), tuple(145-d for d in F)
    M, zero = (145,), (0,)
    rows = [set() for _ in range(bound+1)]
    for width in range(bound+1):
        if width == 5:
            rows[width].add(W)
        if width:
            rows[width].update(image(word) for word in rows[width-1])
        if width >= 14:
            rows[width].update(A+M+word+zero+B for word in rows[width-14])
        for r in range(width//2+1):
            left_A, right_A = W+zero*(r+1)+barF, M*(r+1)+W
            left_B, right_B = W+zero*(r+2)+barW, M*(r+2)+W
            for left, right, middle, shift in ((left_A, right_A, barF, False),
                                                (left_B, right_B, barW, True)):
                if len(left)+len(right) == width:
                    rows[width].add(left+right)
                offset = len(left)+len(right)+2+len(middle)+int(shift)
                if width >= offset:
                    rows[width].update(left+M+(image(word) if shift else word)+zero+middle+right
                                       for word in rows[width-offset])
    return rows


def check_certificate(data, graph):
    assert data["base"] == 146 and data["alphabet_weights"] == {"1": 1, "L": 13, "K": 14}
    assert data["status"] == "complete_base146_three_symbol_literal_codec_certified"
    bound, codec = data["maximum_word_width"], Base146CoreCodec()
    assert bound == 50
    independent_languages = original_graph_languages(graph, bound)
    free_counts = []
    for n in range(bound+1):
        free_counts.append(int(n == 0)+sum(free_counts[n-w] for w in (1, 13, 14) if n >= w))
    totals, transitions = {}, 0
    for state, offset in (("T", 5), ("E", 7), ("R", 6)):
        record, seen = data["states"][state], set()
        assert record["minimum_width"] == offset
        for width, words in enumerate(independent_languages[state]):
            assert len(words) == (free_counts[width-offset] if width >= offset else 0)
            assert len(words) == record["width_counts"][width]
            digest = sha256(json.dumps(sorted(words), separators=(",", ":")).encode()).hexdigest()
            assert digest == record["word_set_sha256"][width]
            for word in words:
                code = codec.decode(word) if state == "T" else codec.decode_auxiliary(word, state)
                assert code not in seen
                seen.add(code)
                assert width == offset+sum({"1": 1, "L": 13, "K": 14}[s] for s in code)
                reconstructed = codec.encode(code) if state == "T" else codec.encode_auxiliary(code, state)
                assert reconstructed == word
                if state == "T":
                    chain = codec.encode_chain(code)
                    for i, core in enumerate(chain):
                        target = chain[i+1] if i < 3 else (145,)+word+(0,)
                        assert half_step(core, i % 2 == 0) == target
                        transitions += 1
                    assert codec.encode("1"+code) == image(word)
                    assert codec.encode("K"+code) == (36, 82, 112, 49, 55, 72, 145)+word+(0, 72, 55, 50, 111, 81, 37)
        totals[state] = len(seen)
        assert len(seen) == record["words_checked"]
    naive = old_operations_plus_K(bound)
    assert list(map(len, naive)) == data["naive_counts"]
    assert all(row <= independent_languages["T"][i] for i, row in enumerate(naive))
    first = next(i for i, row in enumerate(naive) if row != independent_languages["T"][i])
    failure = data["first_K_only_extension_obstruction"]
    assert first == failure["width"] == 32
    assert (len(naive[first]), len(independent_languages["T"][first])) == (failure["naive_count"], failure["complete_count"])
    assert independent_languages["T"][first]-naive[first] == {tuple(row["word"]) for row in failure["missing"]}
    assert [row["code"] for row in failure["missing"]] == ["LK"]
    for sample in data["infinite_obstruction_family_samples"]:
        m, word = sample["m"], tuple(sample["word"])
        assert sample["code"] == "L"+"K"*m and codec.decode(word) == sample["code"]
        assert len(word) == sample["width"] == 18+14*m
        assert [n for n in range(1, len(word)) if word[:n] == word[-n:]] == sample["proper_border_lengths"] == [5]
        assert image(image(word)) == (145,)+word+(0,)
    for sample in data["examples"]:
        chain = tuple(tuple(word) for word in sample["phase_words"])
        assert codec.encode_chain(sample["code"]) == chain
        assert codec.decode(chain[0]) == sample["code"] and len(chain[0]) == sample["width"]
        for i, word in enumerate(chain):
            target = chain[i+1] if i < 3 else (145,)+chain[0]+(0,)
            assert half_step(word, i % 2 == 0) == target
            transitions += 1
    return {"complete_graph_words_checked": totals, "integer_half_steps_checked": transitions,
            "first_K_only_extension_gap": first, "infinite_obstruction_samples": len(data["infinite_obstruction_family_samples"]),
            "nested_examples_checked": len(data["examples"]), "maximum_word_width": bound}


def main():
    path = ROOT/"results/base146_core_codec.json"
    data = json.loads(path.read_text())
    for source, digest in data["sources_sha256"].items():
        assert sha256((ROOT/source).read_bytes()).hexdigest() == digest
    graph_path = ROOT/"results/core_constructor_obstructions.json.gz"
    graph = next(row for row in json.loads(gzip.decompress(graph_path.read_bytes()))["rows"] if row["base"] == 146)
    graph_checks = {**validate_graph(graph), **check_compression(graph)}
    codec_checks = check_certificate(data, graph)
    sources = ("scripts/validate_base146_core_codec.py", "scripts/validate_core_constructor_obstructions.py",
               "results/base146_core_codec.json", "results/core_constructor_obstructions.json.gz")
    report = {"status": "independent_complete_graph_and_base146_codec_checks_passed",
              "sources_sha256": {source: sha256((ROOT/source).read_bytes()).hexdigest() for source in sources},
              "original_graph": graph_checks, **codec_checks,
              "scope": "Original complete carry graph independently checked; all-width bijection follows from the documented elimination and unique parsing, with bounded literal and scalar audits here."}
    (ROOT/"results/base146_core_codec_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(codec_checks))


if __name__ == "__main__":
    main()
