"""Certify the complete base-26 returning-core grammar and width counts.

Only the saved, independently checked all-width graph is used. The
compressed word grammar and rational generating function are checked
against it independently; direct scalar reversal is a separate oracle.
"""

from collections import Counter
import json
from math import comb
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
BASE = 26
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
MAX_WORD_WIDTH = 40
MAX_COUNT_WIDTH = 200


def reverse_width(value, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, BASE)
        result = result*BASE+digit
    assert not value
    return result


def direct_return(value, width):
    initial = value
    for ell in (width, width+1):
        z = value+BASE*reverse_width(value, ell)+BASE-1-BASE**ell
        if not 0 <= z < BASE**(ell+1):
            return False
        value = z+1+reverse_width(z, ell+1)
        if not 0 <= value < BASE**(ell+1):
            return False
    return value == (BASE-1)*BASE**(width+1)+BASE*initial


def image_word(word):
    ell, value = len(word), int(word, BASE)
    z = value+BASE*reverse_width(value, ell)+BASE-1-BASE**ell
    value = z+1+reverse_width(z, ell+1)
    result = []
    for _ in range(ell+1):
        value, digit = divmod(value, BASE)
        result.append(ALPHABET[digit])
    assert not value
    return "".join(reversed(result))


def counting_formula(width):
    m = width-3
    return sum(comb(m-8*j, j) for j in range(m//9+1)) if m >= 0 else 0


def poly_sum(*terms):
    result = Counter()
    for polynomial in terms:
        for power, coefficient in polynomial.items():
            result[power] += coefficient
    return {p: c for p, c in result.items() if c}


def shift(poly, amount):
    return {p+amount: c for p, c in poly.items()}


def main():
    source = ROOT/"results/core_return_automata_bases2_36.json"
    row = next(r for r in json.loads(source.read_text())["rows"] if r["base"] == BASE)
    rows = sorted((r for r in row["states"] if r["can_reach_acceptance"]), key=lambda r: r["state"])
    assert len(rows) == 18
    index = {tuple(r["state"]): i for i, r in enumerate(rows)}
    # Acceptance may belong to an edge even if its target cannot continue.
    # In this base both accepting edge targets survive trimming as well.
    assert all(tuple(e["target"]) in index for r in row["states"]
               for e in r["edges"] if e["even_center_accepting"])
    graph = {i: [{**edge, "target_index": index[tuple(edge["target"])]}
                 for edge in r["edges"] if tuple(edge["target"]) in index]
             for i, r in enumerate(rows)}
    initial = [(index[tuple(s)], s[0]) for s in row["initial_states"] if tuple(s) in index]
    assert initial == [(1, 0), (3, 7), (10, 13)]
    assert sum(map(len, graph.values())) == 24

    # Strong connectivity is checked from each vertex, without an SCC library.
    for start in graph:
        reached, pending = {start}, [start]
        while pending:
            for edge in graph[pending.pop()]:
                target = edge["target_index"]
                if target not in reached:
                    reached.add(target); pending.append(target)
        assert reached == set(graph)

    cycles = []
    for start in graph:
        def visit(state, path, edges):
            for edge in graph[state]:
                target = edge["target_index"]
                if target == start:
                    cycles.append({"states": path, "length": len(path), "edges": edges+[edge]})
                elif target > start and target not in path:
                    visit(target, path+[target], edges+[edge])
        visit(start, [start], [])
    assert len(cycles) == 8
    assert Counter(c["length"] for c in cycles) == {1: 2, 9: 2, 10: 4}

    # K_s counts the middle word before its previously emitted low digit.
    denominator = {0: 1, 1: -1, 9: -1}
    numerators = {
        0: {5: 1}, 1: {4: 1}, 2: {7: 1}, 3: {2: 1, 3: -1},
        4: {8: 1}, 5: {1: 1, 2: -1}, 6: {0: 1, 1: -1},
        7: {3: 1, 4: -1}, 8: {6: 1}, 9: {6: 1},
        10: {3: 1, 4: -1}, 11: {0: 1, 1: -1},
        12: {1: 1, 2: -1}, 13: {8: 1}, 14: {2: 1, 3: -1},
        15: {7: 1}, 16: {4: 1}, 17: {5: 1},
    }
    for s in graph:
        terms = [denominator] if rows[s]["odd_center_accepting"] else []
        for edge in graph[s]:
            terms.append(shift(numerators[edge["target_index"]], 2))
            if edge["even_center_accepting"]:
                terms.append(shift(denominator, 1))
        assert numerators[s] == poly_sum(*terms)
    assert poly_sum(*(shift(numerators[s], 1) for s, _ in initial)) == {3: 1}

    counts = {s: [0]*(MAX_COUNT_WIDTH+1) for s in graph}
    for n in range(MAX_COUNT_WIDTH):
        for s in graph:
            counts[s][n] = int(n == 0 and rows[s]["odd_center_accepting"])
            counts[s][n] += sum(1 for e in graph[s] if n == 1 and e["even_center_accepting"])
            if n >= 2:
                counts[s][n] += sum(counts[e["target_index"]][n-2] for e in graph[s])
    width_counts = [0]+[sum(counts[s][width-1] for s, _ in initial)
                        for width in range(1, MAX_COUNT_WIDTH+1)]
    assert all(width_counts[w] == counting_formula(w) for w in range(MAX_COUNT_WIDTH+1))

    inner = {s: [set() for _ in range(MAX_WORD_WIDTH)] for s in graph}
    words = [set() for _ in range(MAX_WORD_WIDTH+1)]
    for n in range(MAX_WORD_WIDTH):
        for s in graph:
            out = inner[s][n]
            if n == 0 and rows[s]["odd_center_accepting"]:
                out.add("")
            for edge in graph[s]:
                low, high = ALPHABET[edge["low_w_digit"]], ALPHABET[edge["high_w_digit"]]
                if n == 1 and edge["even_center_accepting"]:
                    out.add(high)
                if n >= 2:
                    out.update(high+middle+low for middle in inner[edge["target_index"]][n-2])
            assert len(out) == counts[s][n]
        for s, last in initial:
            words[n+1].update(middle+ALPHABET[last] for middle in inner[s][n])
        assert len(words[n+1]) == width_counts[n+1]

    # Independently reconstruct the compressed four-language word grammar.
    a, b, c, d = "0C9AC", "0JBI", "6E7", "DGFD"
    macro = {name: [set() for _ in range(MAX_WORD_WIDTH+1)] for name in ("R", "X", "Y", "T")}
    def wrap(name, n, left, right):
        inner_width = n-len(left)-len(right)
        return ({left+w+right for w in macro[name][inner_width]}
                if inner_width >= 0 else set())
    for n in range(MAX_WORD_WIDTH+1):
        macro["R"][n] = ({a} if n == len(a) else set()) | ({b} if n == len(b) else set())
        macro["R"][n] |= (wrap("R", n, "0", "P") | wrap("T", n, a+"P", a)
                          | wrap("Y", n, b+"P", b) | wrap("T", n, b+"PP", "0"+b))
        macro["X"][n] = ({c} if n == len(c) else set()) | ({c+a+"P"+c} if n == 12 else set())
        macro["X"][n] |= wrap("T", n, c+a+"P", a+"P"+c) | wrap("R", n, c+"0", "PP"+c)
        macro["Y"][n] = ({d} if n == len(d) else set()) | wrap("R", n, d, "P"+d)
        macro["T"][n] = macro["X"][n] | macro["Y"][n] | wrap("T", n, "P", "0")
        assert macro["T"][n] == words[n]
        assert macro["X"][n] == {w for w in words[n] if w.endswith("7")}
        assert macro["Y"][n] == {w for w in words[n] if w.endswith("D")}
        if n:
            assert {image_word(w) for w in macro["X"][n-1]} == macro["Y"][n]

    enumerated_words = 0
    for values in words:
        for word in values:
            assert word[0] in "6DP" and word[0] != "0"
            assert direct_return(int(word, BASE), len(word))
            if word.endswith("0"):
                assert word.startswith("P") and word[1:-1] in words[len(word)-2]
            enumerated_words += 1
    scalar_checked = 0
    for width in range(1, 5):
        count = sum(direct_return(value, width) for value in range(BASE**width))
        assert count == width_counts[width]
        scalar_checked += BASE**width

    extra_families = []
    for kind in ("even", "odd"):
        for m in (0, 1, 2, 3, 10, 100):
            zero_count, middle = (m+1, "C9AC") if kind == "even" else (m+2, "JBI")
            word = c+"0"*zero_count+middle+"P"*zero_count+c
            assert direct_return(int(word, BASE), len(word))
            extra_families.append({"kind": kind, "parameter": m, "width": len(word), "word": word})
    result = {
        "status": "complete_base26_returning_core_language_certified", "source": str(source.relative_to(ROOT)),
        "proof_document": "docs/base26-complete-core-language.md",
        "reachable_states": row["reachable_state_count"], "coaccessible_states": 18,
        "trimmed_edges": 24, "strongly_connected_components": [list(range(18))],
        "initial_states": [{"state_index": s, "last_digit": last} for s, last in initial],
        "states": [{"index": s, **rows[s], "trimmed_edges": graph[s],
                    "inner_count_numerator": {str(p): c for p, c in numerators[s].items()}} for s in graph],
        "simple_directed_cycles": cycles,
        "inner_count_common_denominator": "1-x-x^9", "all_core_generating_function": "x^3/(1-x-x^9)",
        "primitive_F_tail_representative_generating_function": "x^3*(1-x)/(1-x-x^9)",
        "count_formula": "c_l=sum(binomial(l-3-8*j,j), j=0..floor((l-3)/9)), for l>=3; otherwise zero",
        "state_generating_function_polynomial_identities_checked": 18,
        "count_width_bound": MAX_COUNT_WIDTH,
        "width_counts": [{"width": i, "count": n} for i, n in enumerate(width_counts)],
        "word_grammar_and_graph_equality_checked_through_width": MAX_WORD_WIDTH,
        "distinct_accepted_words_checked_by_integer_core_equations": enumerated_words,
        "full_scalar_enumeration_maximum_width": 4, "full_scalar_core_values_checked": scalar_checked,
        "core_examples_through_width_23": {str(n): sorted(words[n]) for n in range(1, 24)},
        "additional_internal_run_families": extra_families,
        "limitations": ["This classifies only the exact two-core-map return with all stated widths.",
                        "Regularity is asserted for folded paths; the unfolded word grammar is a different representation.",
                        "Distinct exact polynomial tails do not establish numerical orbit disjointness or mathematical novelty."]}
    output = ROOT/"results/base26_complete_core_language.json"
    output.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({key: result[key] for key in (
        "status", "coaccessible_states", "trimmed_edges", "all_core_generating_function",
        "state_generating_function_polynomial_identities_checked",
        "distinct_accepted_words_checked_by_integer_core_equations", "full_scalar_core_values_checked")}))


if __name__ == "__main__":
    main()
