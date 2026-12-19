"""Independent carry, literal-grammar, and border-obstruction checks.

All complete graph transitions use the independent 256-carry oracle.
Polynomial balances and compressed paths are reconstructed separately.
Finite arithmetic checks support, but do not replace, the documented
all-width border lemma and infinite unbordered family.
"""

from collections import Counter, deque
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.core_wrappers import wrap_core_chains
from lychrelf.run_core_lifts import palindromic_run_lift
from validate_core_return_automaton import direct_return, independent_edges, initial_states, odd_center
from validate_shared_core_grammar import graph_language
from validate_universal_core_insertions import core_column_operation


def image(word, base):
    return tuple(core_column_operation(core_column_operation(list(word), base, True), base, False))


def chain(word, base):
    first = tuple(word)
    Z = tuple(core_column_operation(list(first), base, True))
    F = tuple(core_column_operation(list(Z), base, False))
    Y = tuple(core_column_operation(list(F), base, True))
    assert tuple(core_column_operation(list(Y), base, False)) == (base - 1,) + first + (0,)
    return first, Z, F, Y


def integer(word, base):
    value = 0
    for digit in word:
        value = base * value + digit
    return value


def validate_graph(row):
    base, records = row["base"], row["states"]
    states = [tuple(record["state"]) for record in records]
    index = {state: i for i, state in enumerate(states)}
    assert len(index) == len(states) == row["reachable_states"]
    assert row["complete"]
    starts = {index[state] for state in initial_states(base)}
    assert starts == set(row["initial_states"])
    incoming, edges, accepting = [[] for _ in states], [], set()
    for i, (state, record) in enumerate(zip(states, records)):
        actual = {(index[target], low, high, even) for target, low, high, even in independent_edges(base, state)}
        assert actual == set(map(tuple, record["edges"])) and len(actual) == len(record["edges"])
        assert odd_center(base, state) == record["odd"]
        edges.append(actual)
        if record["odd"] or any(edge[3] for edge in actual):
            accepting.add(i)
        for target, *_ in actual:
            incoming[target].append(i)
    reached, pending = set(starts), deque(starts)
    while pending:
        for target, *_ in edges[pending.popleft()]:
            if target not in reached:
                reached.add(target)
                pending.append(target)
    assert reached == set(range(len(states)))
    useful, pending = set(accepting), deque(accepting)
    while pending:
        for source in incoming[pending.popleft()]:
            if source not in useful:
                useful.add(source)
                pending.append(source)
    assert useful == {i for i, record in enumerate(records) if record["useful"]}
    assert len(useful) == row["useful_states"]
    assert sum(map(len, edges)) == row["reachable_edges"]
    assert sum(target in useful for i in useful for target, *_ in edges[i]) == row["useful_edges"]
    counts = [0] * len(row["width_counts"])
    frontier = Counter({i: 1 for i in starts})
    for depth in range(len(counts) // 2 + 1):
        if 2 * depth + 1 < len(counts):
            counts[2 * depth + 1] = sum(n for i, n in frontier.items() if records[i]["odd"])
        if 2 * depth + 2 < len(counts):
            counts[2 * depth + 2] = sum(n for i, n in frontier.items() for edge in edges[i] if edge[3])
        following = Counter()
        for i, n in frontier.items():
            for target, *_ in edges[i]:
                following[target] += n
        frontier = following
    assert counts == row["width_counts"]
    ell = next(width for width, count in enumerate(counts) if count)
    assert ell == row["minimum_core_width"]
    predicted = [0] * len(counts)
    for width in range(len(counts)):
        predicted[width] = int(width == ell) + (predicted[width - 1] if width else 0)
        predicted[width] += predicted[width - 2 * ell - 3] if width >= 2 * ell + 3 else 0
    first = next(width for width in range(len(counts)) if counts[width] != predicted[width])
    failure = row["first_single_seed_count_failure"]
    assert (first, counts[first], predicted[first]) == (failure["width"], failure["actual"], failure["proposed"])
    words = graph_language(row, first)
    assert words[ell] == {tuple(row["shortest_core"])}
    assert words[first] == set(map(tuple, failure["all_words"]))
    assert words[first] - {image(word, base) for word in words[first - 1]} == set(map(tuple, failure["primitive_words"]))
    for word in words[first]:
        assert direct_return(integer(word, base), base, len(word))
    return {"base": base, "states_checked": len(states), "edges_checked": sum(map(len, edges)),
            "count_coefficients_checked": len(counts), "first_single_seed_count_failure": first,
            "words_at_first_failure_checked": len(words[first])}


def check_compression(row):
    record, states = row["compressed_grammar"], row["states"]
    roles = record["roles"]
    assert set(roles) == set("DPXQUYRE") and len(set(roles.values())) == 8
    useful = {i for i, state in enumerate(states) if state["useful"]}
    assert set(roles.values()) <= useful
    initial = {name for name, i in roles.items() if i in row["initial_states"]}
    assert initial == {"P", "X", "Q", "Y"}
    assert {states[roles[name]]["state"][0] for name in initial} == {0, 37, 73}
    W = (36, 10, 92, 9, 37)
    F, A, B = image(W, 146), (36, 82, 112, 49, 55, 72), (72, 55, 50, 111, 81, 37)
    M, zero, p, h = (145,), (0,), (37,), (73,)
    bar = lambda word: tuple(145 - d for d in word)
    beta = zero + bar(W)
    expected = [
        ("D", "P", M, zero, ()), ("D", "Y", M, h, ()),
        ("P", "P", M, zero, ()), ("P", "X", M, p, ()),
        ("P", "Q", M, p, ()), ("P", "Y", M, h, ()),
        ("X", "E", W, M + W[:-1], (W[:-1],)),
        ("Q", "P", A, zero + B[:-1], ()),
        ("U", "P", bar(F), zero + bar(F)[:-1], (bar(F)[:-1],)),
        ("U", "E", B, M + A[:-1], ()),
        ("Y", "D", bar(B), zero + bar(A)[:-1], ()),
        ("Y", "R", F, M + F[:-1], (F[:-1],)),
        ("R", "U", zero, (72,), ()),
        ("R", "R", zero + bar(A), M + bar(B), ()),
        ("R", "D", beta, beta, (beta,)),
        ("R", "R", zero, M, ()),
        ("E", "U", zero, (72,), ()), ("E", "R", zero, M, ()),
    ]
    actual, interiors, covered = [], [], set()
    for path in record["paths"]:
        vertices, edges = path["vertices"], path["edges"]
        assert vertices[0] == roles[path["source"]] and vertices[-1] == roles[path["target"]]
        assert len(vertices) == len(edges) + 1
        left, right, terminals = (), (), []
        for i, (source, edge) in enumerate(zip(vertices, edges)):
            assert edge in states[source]["edges"] and edge[0] == vertices[i + 1] and edge[0] in useful
            if states[source]["odd"]:
                terminals.append(left + right)
            if edge[3]:
                terminals.append(left + (edge[2],) + right)
            left, right = left + (edge[2],), (edge[1],) + right
            covered.add((source, tuple(edge)))
        assert (left, right, tuple(terminals)) == (tuple(path["left"]), tuple(path["right"]), tuple(map(tuple, path["terminals"])))
        actual.append((path["source"], path["target"], left, right, tuple(terminals)))
        interiors.extend(vertices[1:-1])
    assert sorted(actual) == sorted(expected)
    assert len(interiors) == len(set(interiors)) and set(interiors) == useful - set(roles.values())
    assert covered == {(i, tuple(edge)) for i in useful for edge in states[i]["edges"] if edge[0] in useful}
    assert len(useful) == record["useful_vertices_covered"] == 48
    assert len(covered) == record["useful_edges_covered"] == 58
    assert all(not states[i]["odd"] for i in roles.values())
    assert all(edge[0] in useful for state in states for edge in state["edges"] if edge[3])
    return {"junctions_checked": len(roles), "literal_paths_checked": len(actual),
            "useful_vertices_covered": len(useful), "useful_edges_covered": len(covered)}


def check_polynomials(row):
    record = row["polynomial_certificate"]
    poly = lambda raw: {int(d): c for d, c in raw.items() if c}
    denominator = poly(record["denominator"])
    assert denominator == {0: 1, 1: -1, 13: -1, 14: -1}
    numerators = {int(i): poly(raw) for i, raw in record["state_numerators"].items()}
    assert set(numerators) == {i for i, state in enumerate(row["states"]) if state["useful"]}

    def subtract(target, source, shift=0):
        for degree, coefficient in source.items():
            target[degree + shift] -= coefficient

    for i, numerator in numerators.items():
        residual = Counter(numerator)
        if row["states"][i]["odd"]:
            subtract(residual, denominator)
        for target, _, _, even in row["states"][i]["edges"]:
            if even:
                subtract(residual, denominator, 1)
            if target in numerators:
                subtract(residual, numerators[target], 2)
        assert not any(residual.values())
    total = Counter()
    for i in row["initial_states"]:
        for degree, coefficient in numerators.get(i, {}).items():
            total[degree + 1] += coefficient
    assert {degree: coefficient for degree, coefficient in total.items() if coefficient} == poly(record["core_numerator"]) == {5: 1}
    assert len(numerators) == record["identities_checked"] == 48
    assert max(max(p, default=0) for p in numerators.values()) == record["maximum_numerator_degree"] == 18
    return {"exact_polynomial_identities_checked": len(numerators), "maximum_numerator_degree": 18}


def normalize146(word):
    current, phase = tuple(word), 0
    while current[-1] == 0:
        assert current[0] == 145
        current, phase = current[1:-1], phase + 2
    if current[-1] == 73:
        following = image(current, 146)
        assert following[0] == 145 and following[-1] == 0
        current, phase = following[1:-1], phase + 1
    assert current[-1] == 37
    return current, phase


def bounded_structural_checks(row):
    words = graph_language(row, 40)
    normal_forms = images = 0
    for at_width in words:
        for word in at_width:
            following = image(word, 146)
            assert image(following, 146) == (145,) + word + (0,)
            primitive, phase = normalize146(word)
            assert primitive in words[len(primitive)] and primitive[-1] == 37
            assert len(word) == len(primitive) + phase
            rebuilt = primitive if phase % 2 == 0 else image(primitive, 146)
            rebuilt = (145,) * (phase // 2) + rebuilt + (0,) * (phase // 2)
            assert rebuilt == word
            normal_forms += 1
            images += 2
    record = row["infinite_unbordered_family"]
    W, A, B = tuple(record["middle"]), tuple(record["left"]), tuple(record["right"])
    assert W == (36, 10, 92, 9, 37)
    assert A == (36, 82, 112, 49, 55, 72) and B == (72, 55, 50, 111, 81, 37)
    for sample in record["samples"]:
        r = sample["repetitions"]
        word = A + (145,) * (r + 1) + W + (0,) * (r + 1) + B
        assert tuple(sample["word"]) == word and len(word) == sample["width"] == 19 + 2 * r
        assert all(word[:n] != word[-n:] for n in range(1, len(word)))
        assert direct_return(integer(word, 146), 146, len(word))
        if len(word) <= 40:
            assert word in words[len(word)]
    primitives = (W, tuple(record["samples"][0]["word"]),
                  tuple(palindromic_run_lift(chain(W, 146), 146, [("A", 0)])[0]))
    inners = (W, image(W, 146), primitives[1])
    checked = 0
    for primitive in primitives:
        source = primitive
        for phase in range(6):
            source_chain = chain(source, 146)
            outputs = [palindromic_run_lift(source_chain, 146, symbols)
                       for symbols in ([("A", 0)], [("B", 2)], [("A", 0), ("B", 1), ("A", 0)])]
            outputs += [wrap_core_chains(source_chain, chain(inner, 146), 146, kind, r)
                        for inner in inners for kind in ("I", "II") for r in (0, 1)]
            for output in outputs:
                for i, word in enumerate(output):
                    target = output[i + 1] if i < 3 else [145] + list(output[0]) + [0]
                    assert core_column_operation(word, 146, i % 2 == 0) == list(target)
                root, removed = normalize146(output[0])
                assert removed == phase and len(root) > 2 * len(primitive)
                assert root[:len(primitive)] == root[-len(primitive):] == primitive
                checked += 1
            source = image(source, 146)
    return {"base146_word_bound": 40, "complete_core_normal_forms_checked": normal_forms,
            "core_images_checked": images, "unbordered_family_examples_checked": len(record["samples"]),
            "normalized_constructor_border_checks": checked,
            "constructor_outer_phase_range": [0, 5]}


def main():
    path = ROOT / "results/core_constructor_obstructions.json.gz"
    data = json.loads(gzip.decompress(path.read_bytes()))
    for source, digest in data["sources_sha256"].items():
        assert sha256((ROOT / source).read_bytes()).hexdigest() == digest
    rows = [validate_graph(row) for row in data["rows"]]
    assert [row["base"] for row in rows] == [2, 50, 98, 146, 1286]
    target = next(row for row in data["rows"] if row["base"] == 146)
    specialized = {**check_compression(target), **check_polynomials(target), **bounded_structural_checks(target)}
    sources = ("results/core_constructor_obstructions.json.gz", "scripts/validate_core_constructor_obstructions.py",
               "scripts/validate_core_return_automaton.py", "scripts/validate_shared_core_grammar.py",
               "scripts/validate_universal_core_insertions.py")
    report = {"status": "independent_complete_graph_grammar_and_border_checks_passed",
              "sources_sha256": {source: sha256((ROOT / source).read_bytes()).hexdigest() for source in sources},
              "rows": rows, "base146": specialized,
              "scope": "Complete finite-graph and polynomial checks establish all-width language/count facts. The separate documented normalized-border lemma turns the infinite unbordered family into a no-finite-seed theorem. Numerical normal forms and constructor examples are bounded audits only."}
    (ROOT / "results/core_constructor_obstruction_validation.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"states_checked": sum(row["states_checked"] for row in rows),
                      "edges_checked": sum(row["edges_checked"] for row in rows), "base146": specialized}))


if __name__ == "__main__":
    main()
