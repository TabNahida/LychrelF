"""Compress three complete returning-core graphs to one labeled skeleton.

This is an exact finite graph certificate, not a fit to word counts.
Only the separately validated complete source graphs are used.
"""

from collections import Counter
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def number(word, base):
    value = 0
    for digit in word:
        value = value*base+digit
    return value


def digits(value, width, base):
    out = []
    for _ in range(width):
        value, digit = divmod(value, base)
        out.append(digit)
    assert value == 0
    return tuple(reversed(out))


def core_image(word, base):
    width = len(word)
    z = number(word, base)+base*number(word[::-1], base)+base-1-base**width
    assert 0 <= z < base**(width+1)
    Z = digits(z, width+1, base)
    f = z+number(Z[::-1], base)+1
    assert 0 <= f < base**(width+1)
    return digits(f, width+1, base)


def graph_words(row, width):
    states = row["states"]

    @lru_cache(None)
    def inner(index, size):
        if size < 0:
            return ()
        state = states[index]
        result = [()] if size == 0 and state["odd"] else []
        for target, low, high, even in state["edges"]:
            if size == 1 and even:
                result.append((high,))
            if size >= 2 and states[target]["useful"]:
                result.extend((high,)+word+(low,) for word in inner(target, size-2))
        assert len(result) == len(set(result))
        return tuple(result)

    result = [word+(states[i]["state"][0],)
              for i in row["initial_states"] if states[i]["useful"]
              for word in inner(i, width-1)]
    assert len(result) == len(set(result))
    return sorted(result)


def certify(row):
    base, ell = row["base"], row["minimum_core_width"]
    maximum, half, quarter = base-1, base//2, (base+2)//4
    states = row["states"]
    useful = {i for i, state in enumerate(states) if state["useful"]}
    by_state = {tuple(state["state"]): i for i, state in enumerate(states)}
    initial = {states[i]["state"][0]: i for i in row["initial_states"] if i in useful}
    assert set(initial) == {0, quarter, half}
    roles = {"P": initial[0], "X": initial[quarter], "Y": initial[half],
             "D": by_state[(0, half-1, 0, 1, 1, 0, 0, 0, 1, 0)],
             "U": by_state[(half-1, 0, 0, 0, 0, 1, 1, 0, 0, 1)],
             "R": by_state[(maximum, 0, 1, 0, 0, 1, 1, 0, 0, 1)],
             "E": by_state[(maximum, half, 1, 0, 0, 1, 1, 1, 0, 1)]}
    reverse_roles = {index: name for name, index in roles.items()}
    assert len(reverse_roles) == 7 and set(reverse_roles) <= useful
    outgoing = {i: [edge for edge in states[i]["edges"] if edge[0] in useful] for i in useful}
    incoming = Counter(edge[0] for edges in outgoing.values() for edge in edges)
    assert all(len(outgoing[i]) == incoming[i] == 1 for i in useful-set(reverse_roles))
    assert all(not states[i]["odd"] for i in roles.values())
    assert all(edge[0] in useful for state in states for edge in state["edges"] if edge[3])
    W, = graph_words(row, ell)
    F = core_image(W, base)
    assert len(F) == ell+1 and W[-1] == quarter and F[-1] == half
    barW = tuple(maximum-d for d in W)
    barF = tuple(maximum-d for d in F)
    short = {("D", "P"): (0, maximum), ("D", "Y"): (half, maximum),
             ("P", "P"): (0, maximum), ("P", "X"): (quarter, maximum),
             ("P", "Y"): (half, maximum), ("R", "R"): (maximum, 0),
             ("R", "U"): (half-1, 0), ("E", "U"): (half-1, 0),
             ("E", "R"): (maximum, 0)}
    long = {("X", "E"): (W, (maximum,)+W[:-1], W[:-1]),
            ("Y", "R"): (F, (maximum,)+F[:-1], F[:-1]),
            ("U", "P"): (barF, (0,)+barF[:-1], barF[:-1]),
            ("R", "D"): ((0,)+barW, (0,)+barW, (0,)+barW)}
    paths, covered_edges, internal = [], set(), []
    for role, start in roles.items():
        for first in outgoing[start]:
            vertices, edges = [start], [first]
            while edges[-1][0] not in reverse_roles:
                vertex = edges[-1][0]
                assert vertex not in vertices
                vertices.append(vertex)
                edges.append(outgoing[vertex][0])
            vertices.append(edges[-1][0])
            target = reverse_roles[vertices[-1]]
            highs, lows, terminals = [], [], []
            for vertex, edge in zip(vertices, edges):
                if states[vertex]["odd"]:
                    terminals.append(tuple(highs+list(reversed(lows))))
                if edge[3]:
                    terminals.append(tuple(highs+[edge[2]]+list(reversed(lows))))
                covered_edges.add((vertex, tuple(edge)))
                highs.append(edge[2]); lows.append(edge[1])
            right = tuple(reversed(lows))
            key = role, target
            if key in short:
                low, high = short[key]
                assert len(edges) == 1 and tuple(highs) == (high,) and right == (low,) and not terminals
            else:
                high, low, terminal = long[key]
                assert (tuple(highs), right, terminals) == (high, low, [terminal])
            internal.extend(vertices[1:-1])
            paths.append({"source": role, "target": target, "length": len(edges),
                          "vertices": vertices, "edges": edges, "left_word": highs,
                          "right_word": right, "terminal_words": terminals})
    assert len(internal) == len(set(internal))
    assert set(internal) == useful-set(reverse_roles)
    assert covered_edges == {(i, tuple(e)) for i in useful for e in outgoing[i]}
    assert len(paths) == len(short)+len(long)
    assert {(p["source"], p["target"]) for p in paths} == set(short)|set(long)
    assert len(useful) == 4*ell+6 and len(covered_edges) == 4*ell+12
    macro = {name: [p for p in paths if p["source"] == name] for name in roles}
    cycles = []
    for start in sorted(roles):
        def visit(current, visited, weight):
            for path in macro[current]:
                target = path["target"]
                if target == start:
                    cycles.append({"roles": visited, "length": weight+path["length"]})
                elif target > start and target not in visited:
                    visit(target, visited+[target], weight+path["length"])
        visit(start, [start], 0)
    gap = 2*ell+3
    assert Counter(c["length"] for c in cycles) == {1: 2, gap: 2, gap+1: 4}
    a, d = (0,)+barF, F
    beta = (0,)+barW
    missing = [W+a+(maximum,)+F+a+(maximum,)+W,
               W+(0,)+beta+(maximum,)+F+beta+(maximum, maximum)+W]
    first_width = ell+2*gap+1
    at_first = [w for w in graph_words(row, first_width) if w[-1] == quarter]
    single = W+(0,)*(ell+3)+barF+(maximum,)*(ell+3)+W
    assert set(at_first) == set(missing+[single])
    # A zero-run fixes its length; the next digit distinguishes A from B.
    assert barF[0] != barW[0] and barF[0] and barW[0]
    assert W[0] != F[0] and W[0] and F[0] and W[-1]
    return {"base": base, "minimum_core_width": ell, "gap": gap,
            "useful_state_count": len(useful), "useful_edge_count": len(covered_edges),
            "roles": roles, "minimal_core_W": W, "raw_image_F": F,
            "literal_a": a, "literal_beta": beta, "compressed_paths": paths,
            "simple_weighted_cycles": cycles,
            "word_audit_bound": first_width+4,
            "fixed_source_run_palindrome_obstruction": {
                "first_missing_width": first_width, "all_primitive_words_at_width": at_first,
                "missing_words": missing, "sole_run_palindrome_word": single,
                "full_primitive_count": 3, "fixed_source_run_palindrome_count": 1}}


def main():
    source = ROOT/"results/shared_core_languages.json.gz"
    validation = ROOT/"results/shared_core_language_validation.json"
    validated = json.loads(validation.read_text())
    assert validated["status"] == "independently_verified"
    assert validated["source_sha256"] == sha256(source.read_bytes()).hexdigest()
    data = json.loads(gzip.decompress(source.read_bytes()))
    rows = [certify(row) for row in data["rows"] if row["base"] in (26, 1010, 1106)]
    report = {"status": "common_labeled_seven_junction_skeleton_certified",
              "proof_document": "docs/shared-core-grammar.md", "novelty_claimed": False,
              "sources_sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                                 for p in (source, validation, Path(__file__))},
              "rows": rows,
              "criterion": "Exact coverage by the seven-role labeled skeleton, including every terminal and useful initial state.",
              "failed_generalization": [{"base": r["base"], "actual_useful_states": r["useful_states"],
                  "required_for_this_skeleton": 4*r["minimum_core_width"]+6}
                  for r in data["rows"] if r["base"] in (50, 1286)],
              "limitations": ["Only the exact two-core-map architecture is classified.",
                              "The skeleton is a sufficient finite criterion, not an all-base classification.",
                              "Fixed-source run-palindromic lifts form a strict subset; arbitrary iterated transformations are not classified."]}
    (ROOT/"results/shared_core_grammar.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps([{k: row[k] for k in ("base", "useful_state_count", "useful_edge_count", "word_audit_bound")}
                      for row in rows]))


if __name__ == "__main__":
    main()
