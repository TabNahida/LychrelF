"""Independent graph, path-cover, reciprocal, and integer codec audits."""

from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.branch_core_codec import BranchCoreCode, BranchCoreCodec
from validate_core_constructor_obstructions import validate_graph
from validate_core_return_automaton import direct_return
from validate_shared_core_grammar import graph_language


def path_word(edges):
    return tuple(e[2] for e in edges), tuple(e[1] for e in reversed(edges))


def audit_compression(row, source):
    states, nodes = source["states"], row["nodes"]
    useful = {i for i, s in enumerate(states) if s["useful"]}
    junctions = {n["state_index"] for n in nodes}
    assert len(junctions) == len(nodes) and junctions <= useful
    initials = {(nodes[s["node"]]["state_index"], s["low_digit"]) for s in row["initials"]}
    assert initials == {(i, states[i]["state"][0]) for i in source["initial_states"] if i in useful}
    assert len(initials) == len(row["initials"])
    covered, interiors, terminal_checks = set(), set(), 0
    for node in nodes:
        origin, expected_stops, first_edges = node["state_index"], Counter(), []
        if states[origin]["odd"]:
            expected_stops[(), (), "odd"] += 1
        for edge in states[origin]["edges"]:
            if edge[3]:
                expected_stops[(edge[2],), (tuple(edge),), "even"] += 1
        for path in node["paths"]:
            vertices, edges = path["vertices"], path["edges"]
            assert len(edges) and len(vertices) == len(edges)+1
            assert vertices[0] == origin and vertices[-1] == nodes[path["target"]]["state_index"]
            assert not (set(vertices[1:-1]) & junctions)
            first_edges.append(tuple(edges[0]))
            for step, (s, edge) in enumerate(zip(vertices, edges)):
                assert edge in states[s]["edges"] and edge[0] == vertices[step+1]
                assert edge[0] in useful
                covered.add((s, tuple(edge)))
                if step:
                    interiors.add(s)
                    out = [e for e in states[s]["edges"] if e[0] in useful]
                    assert len(out) == 1 and out[0] == edge
                    left, right = path_word(edges[:step])
                    if states[s]["odd"]:
                        expected_stops[left+right, tuple(map(tuple, edges[:step])), "odd"] += 1
                    for ending in states[s]["edges"]:
                        if ending[3]:
                            expected_stops[left+(ending[2],)+right,
                                           tuple(map(tuple, edges[:step]+[ending])), "even"] += 1
            left, right = path_word(edges)
            assert tuple(path["left"]) == left and tuple(path["right"]) == right
        assert Counter(first_edges) == Counter(tuple(e) for e in states[origin]["edges"] if e[0] in useful)
        actual_stops = Counter()
        for stop in node["terminals"]:
            vertices, edges = stop["vertices"], stop["edges"]
            assert vertices[0] == origin and len(vertices) == len(edges)+1
            for step, (s, edge) in enumerate(zip(vertices, edges)):
                assert edge in states[s]["edges"] and edge[0] == vertices[step+1]
            if stop["center"] == "odd":
                assert states[vertices[-1]]["odd"]
                left, right = path_word(edges)
                expected = left+right
            else:
                assert stop["center"] == "even" and edges[-1][3]
                left, right = path_word(edges[:-1])
                expected = left+(edges[-1][2],)+right
            assert tuple(stop["word"]) == expected
            actual_stops[expected, tuple(map(tuple, edges)), stop["center"]] += 1
            terminal_checks += 1
        assert actual_stops == expected_stops
    assert interiors == useful-junctions
    assert covered == {(i, tuple(e)) for i in useful for e in states[i]["edges"] if e[0] in useful}
    return {"junctions": len(nodes), "paths": sum(len(n["paths"]) for n in nodes),
            "terminal_productions": terminal_checks, "covered_useful_states": len(useful),
            "covered_useful_edges": len(covered)}


def graph_counts(source, bound):
    states = source["states"]
    frontier = Counter({i: 1 for i in source["initial_states"]})
    counts = [0]*(bound+1)
    for depth in range(bound//2+1):
        if 2*depth+1 <= bound:
            counts[2*depth+1] = sum(n for i, n in frontier.items() if states[i]["odd"])
        if 2*depth+2 <= bound:
            counts[2*depth+2] = sum(n for i, n in frontier.items() for e in states[i]["edges"] if e[3])
        following = Counter()
        for i, n in frontier.items():
            for target, *_ in states[i]["edges"]:
                following[target] += n
        frontier = following
    return counts


def enumerate_codes(codec, bound):
    """Enumerate accepted codes directly, without using the decoder."""
    by_width = [set() for _ in range(bound+1)]
    for initial, start in enumerate(codec.record["initials"]):
        pending = [(start["node"], (), 1)]
        while pending:
            state, steps, used = pending.pop()
            node = codec.nodes[state]
            for terminal, stop in enumerate(node["terminals"]):
                if used+len(stop["word"]) <= bound:
                    code = BranchCoreCode(initial, steps, terminal)
                    word = codec.encode(code)
                    assert len(word) == used+len(stop["word"])
                    assert word not in by_width[len(word)]
                    assert codec.decode(word) == code
                    by_width[len(word)].add(word)
            for choice, path in enumerate(node["paths"]):
                added = 2*len(path["left"])
                if used+added <= bound:
                    pending.append((path["target"], steps+(choice,), used+added))
    return by_width


def main():
    certificate_path = ROOT / "results/branch_core_codecs.json"
    raw = certificate_path.read_bytes()
    certificate = json.loads(raw)
    source_raw = (ROOT / certificate["source"]).read_bytes()
    assert sha256(source_raw).hexdigest() == certificate["source_sha256"]
    sources = {r["base"]: r for r in json.loads(gzip.decompress(source_raw))["rows"]}
    audits = []
    for row in certificate["rows"]:
        base, source = row["base"], sources[row["base"]]
        audit = {"base": base, "original_graph": validate_graph(source),
                 "compression": audit_compression(row, source)}
        codec = BranchCoreCodec(base, certificate)
        counts = graph_counts(source, 100)
        assert counts == codec.counts(100) == row["counts_through_width_100"]
        obstruction, ell = row["free_word_obstruction"], row["minimum_width"]
        assert next(n for n, count in enumerate(counts) if count) == ell
        degree = obstruction["first_positive_reciprocal_degree"]
        inverse = obstruction["reciprocal_prefix"]
        assert inverse[0] == counts[ell] == 1 and len(inverse) == degree+1
        assert inverse[-1] > 0 and all(c <= 0 for c in inverse[1:-1])
        for n in range(degree+1):
            assert sum(counts[ell+j]*inverse[n-j] for j in range(n+1)) == int(n == 0)
        weights = {int(d): v for d, v in obstruction["forced_alphabet_weights"].items()}
        assert weights == {d: -inverse[d] for d in range(1, degree) if inverse[d]}
        free = [1]
        for n in range(1, degree+1):
            free.append(sum(m*free[n-w] for w, m in weights.items() if n >= w))
        assert free[:degree] == counts[ell:ell+degree]
        assert free[-1] == obstruction["forced_free_word_count"] > counts[ell+degree]
        assert obstruction["actual_count"] == counts[ell+degree]
        assert obstruction["contradiction_width"] == ell+degree
        whole = graph_language(source, 60)
        encoded = enumerate_codes(codec, 60)
        assert whole == encoded
        arithmetic = 0
        for words in whole:
            for word in words:
                value = 0
                for digit in word:
                    value = value*base+digit
                assert direct_return(value, base, len(word))
                arithmetic += 1
        # A random subset of longer legal paths checks state retention and
        # arithmetic well past the exhaustive literal window.
        rng, long_checks, maximum_width = random.Random(base), 0, 0
        for trial in range(30):
            initial = rng.randrange(len(row["initials"]))
            state, steps = row["initials"][initial]["node"], []
            for _ in range(1000):
                node = codec.nodes[state]
                if len(steps) >= 30+trial and node["terminals"]:
                    code = BranchCoreCode(initial, tuple(steps), rng.randrange(len(node["terminals"])))
                    word = codec.encode(code)
                    assert codec.decode(word) == code
                    value = 0
                    for digit in word:
                        value = value*base+digit
                    assert direct_return(value, base, len(word))
                    maximum_width = max(maximum_width, len(word))
                    long_checks += 1
                    break
                choice = rng.randrange(len(node["paths"]))
                steps.append(choice)
                state = node["paths"][choice]["target"]
            else:
                raise AssertionError("the deterministic long-code audit failed to terminate")
        audit.update({"exact_count_coefficients": len(counts), "literal_exhaustion_width": 60,
                      "literal_round_trips_and_integer_returns": arithmetic,
                      "long_code_checks": long_checks, "maximum_long_code_width": maximum_width,
                      "free_word_obstruction": obstruction})
        audits.append(audit)
        print(base, "complete graph and compression passed;", arithmetic,
              "exhaustive words;", long_checks, "long codes")
    output = {"certificate_sha256": sha256(raw).hexdigest(),
              "source_sha256": sha256(source_raw).hexdigest(), "rows": audits,
              "interpretation": "Complete graph and path-cover proofs are all-width; literal and integer audits are bounded."}
    (ROOT / "results/branch_core_codec_validation.json").write_text(json.dumps(output, indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
