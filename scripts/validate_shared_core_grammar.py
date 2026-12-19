"""Independently audit the common literal grammar and its normal forms.

Recheck useful transitions with the 256-carry oracle, then compare the
four-language word grammar with the complete source automaton. The full
source graph's earlier independent closure audit is bound by SHA256.
"""

from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path

from validate_core_return_automaton import independent_edges, initial_states, odd_center

ROOT = Path(__file__).resolve().parents[1]


def value(word, base):
    return sum(digit*base**i for i, digit in enumerate(reversed(word)))


def word(value_, width, base):
    result = [0]*width
    for i in range(width-1, -1, -1):
        value_, result[i] = divmod(value_, base)
    assert value_ == 0
    return tuple(result)


def image(digits, base):
    width = len(digits)
    z = value(digits, base)+base*value(digits[::-1], base)+base-1-base**width
    assert 0 <= z < base**(width+1)
    reversed_z = value(word(z, width+1, base)[::-1], base)
    return word(z+reversed_z+1, width+1, base)


def graph_language(row, bound):
    states = row["states"]
    useful = {i for i, state in enumerate(states) if state["useful"]}
    inner = {i: [set() for _ in range(bound)] for i in useful}
    whole = [set() for _ in range(bound+1)]
    for size in range(bound):
        for i in useful:
            if size == 0 and states[i]["odd"]:
                inner[i][size].add(())
            for target, low, high, even in states[i]["edges"]:
                if size == 1 and even:
                    inner[i][size].add((high,))
                if size >= 2 and target in useful:
                    inner[i][size].update((high,)+w+(low,) for w in inner[target][size-2])
        for i in row["initial_states"]:
            if i in useful:
                whole[size+1].update(w+(states[i]["state"][0],) for w in inner[i][size])
    return whole


def compressed_language(W, F, base, bound):
    M = (base-1,)
    a = (0,)+tuple(base-1-d for d in F)
    beta = (0,)+tuple(base-1-d for d in W)
    languages = {name: [set() for _ in range(bound+1)] for name in ("R", "X", "Y", "T")}

    def wrap(name, size, left, right):
        remaining = size-len(left)-len(right)
        return {left+w+right for w in languages[name][remaining]} if remaining >= 0 else set()

    for size in range(bound+1):
        languages["R"][size] = {w for w in (a, beta) if len(w) == size}
        languages["R"][size] |= (wrap("R", size, (0,), M) | wrap("T", size, a+M, a)
                                 | wrap("Y", size, beta+M, beta)
                                 | wrap("T", size, beta+M+M, (0,)+beta))
        languages["X"][size] = {w for w in (W, W+a+M+W) if len(w) == size}
        languages["X"][size] |= (wrap("T", size, W+a+M, a+M+W)
                                 | wrap("R", size, W+(0,), M+M+W))
        languages["Y"][size] = ({F} if size == len(F) else set()) | wrap("R", size, F, M+F)
        languages["T"][size] = (languages["X"][size] | languages["Y"][size]
                                 | wrap("T", size, M, (0,)))
    return languages


def run_symbols(digits, W, F, base):
    """Decode the prefix code of fixed-source run blocks, if possible."""
    remaining, symbols = digits, []
    barW, barF = [tuple(base-1-d for d in w) for w in (W, F)]
    while remaining != W:
        if remaining[:len(W)] != W:
            return None
        pos = len(W)
        while pos < len(remaining) and remaining[pos] == 0:
            pos += 1
        run = pos-len(W)
        if run >= 1 and remaining[pos:pos+len(barF)] == barF:
            kind, extension, middle = "A", run-1, barF
        elif run >= 2 and remaining[pos:pos+len(barW)] == barW:
            kind, extension, middle = "B", run-2, barW
        else:
            return None
        pos += len(middle)
        if remaining[pos:pos+run] != (base-1,)*run:
            return None
        symbols.append((kind, extension))
        remaining = remaining[pos+run:]
    return symbols


def audit(record, source):
    base, bound = record["base"], record["word_audit_bound"]
    states = source["states"]
    index = {tuple(s["state"]): i for i, s in enumerate(states)}
    useful = {i for i, s in enumerate(states) if s["useful"]}
    assert {index[s] for s in initial_states(base)} == set(source["initial_states"])
    edges_checked = 0
    for i in useful:
        state = tuple(states[i]["state"])
        actual = {(index[t], low, high, even) for t, low, high, even in independent_edges(base, state)}
        assert actual == {tuple(edge) for edge in states[i]["edges"]}
        assert odd_center(base, state) == states[i]["odd"]
        edges_checked += len(actual)

    # Independently bind every compressed path, terminal, and graph edge.
    covered, interiors = set(), []
    role_ids = set(record["roles"].values())
    for path in record["compressed_paths"]:
        assert path["vertices"][0] == record["roles"][path["source"]]
        assert path["vertices"][-1] == record["roles"][path["target"]]
        left, right, stops = (), (), []
        for i, edge in zip(path["vertices"], path["edges"]):
            assert edge in states[i]["edges"] and edge[0] in useful
            assert edge[0] == path["vertices"][len(left)+1]
            if states[i]["odd"]:
                stops.append(left+right)
            if edge[3]:
                stops.append(left+(edge[2],)+right)
            left, right = left+(edge[2],), (edge[1],)+right
            covered.add((i, tuple(edge)))
        assert list(left) == path["left_word"] and list(right) == path["right_word"]
        assert [list(s) for s in stops] == path["terminal_words"]
        assert len(left) == path["length"]
        interiors.extend(path["vertices"][1:-1])
    assert len(interiors) == len(set(interiors)) and set(interiors) == useful-role_ids
    assert covered == {(i, tuple(e)) for i in useful for e in states[i]["edges"] if e[0] in useful}
    W, F = tuple(record["minimal_core_W"]), tuple(record["raw_image_F"])
    assert image(W, base) == F
    whole = graph_language(source, bound)
    macro = compressed_language(W, F, base, bound)
    assert macro["T"] == whole
    totals, primitive_totals, run_totals = [], [], []
    arithmetic_checked = normal_forms = 0
    for width, words in enumerate(whole):
        assert macro["X"][width] == {w for w in words if w[-1] == W[-1]}
        assert macro["Y"][width] == {w for w in words if w[-1] == F[-1]}
        if width:
            assert {image(w, base) for w in macro["X"][width-1]} == macro["Y"][width]
        for w in words:
            assert image(image(w, base), base) == (base-1,)+w+(0,)
            arithmetic_checked += 1
            current, padding = w, 0
            while current[-1] == 0:
                assert current[0] == base-1
                current, padding = current[1:-1], padding+1
            assert current in macro["X"][len(current)] | macro["Y"][len(current)]
            if current[-1] == F[-1]:
                second = image(current, base)
                assert second[0] == base-1 and second[-1] == 0
                primitive, exponent = second[1:-1], 2*padding+1
                assert image(primitive, base) == current
            else:
                primitive, exponent = current, 2*padding
            assert primitive in macro["X"][len(primitive)]
            assert width == len(primitive)+exponent
            normal_forms += 1
        run_count = 0
        for w in macro["X"][width]:
            symbols = run_symbols(w, W, F, base)
            run_count += symbols is not None and symbols == symbols[::-1]
        totals.append(len(words)); primitive_totals.append(len(macro["X"][width])); run_totals.append(run_count)
    ell, gap = len(W), 2*len(W)+3
    expected = [0]*(bound+1)
    palindrome = [0]*(bound+1)
    for width in range(bound+1):
        expected[width] = int(width == ell)+(expected[width-1] if width else 0)+(expected[width-gap] if width >= gap else 0)
        palindrome[width] = int(width == 0)+int(width >= gap)+sum(palindrome[width-2*d] for d in range(gap, width//2+1))
    assert totals == expected
    assert primitive_totals == [expected[w]-(expected[w-1] if w else 0) for w in range(bound+1)]
    assert run_totals == [palindrome[w-ell] if w >= ell else 0 for w in range(bound+1)]
    first = next(w for w in range(bound+1) if primitive_totals[w] != run_totals[w])
    assert first == record["fixed_source_run_palindrome_obstruction"]["first_missing_width"]
    for missing in record["fixed_source_run_palindrome_obstruction"]["missing_words"]:
        missing = tuple(missing)
        assert missing in macro["X"][len(missing)] and run_symbols(missing, W, F, base) is None
    return {"base": base, "useful_states_reaudited": len(useful),
            "all_outgoing_useful_state_edges_reaudited": edges_checked,
            "compressed_paths_checked": len(record["compressed_paths"]),
            "word_comparison_max_width": bound, "distinct_core_words_checked": arithmetic_checked,
            "normal_forms_checked": normal_forms, "core_width_counts": totals,
            "primitive_width_counts": primitive_totals, "run_palindrome_width_counts": run_totals,
            "first_strict_subset_width": first}


def main():
    path = ROOT/"results/shared_core_grammar.json"
    data = json.loads(path.read_text())
    for source, digest in data["sources_sha256"].items():
        assert sha256((ROOT/source).read_bytes()).hexdigest() == digest
    original = json.loads(gzip.decompress((ROOT/"results/shared_core_languages.json.gz").read_bytes()))
    sources = {r["base"]: r for r in original["rows"]}
    rows = [audit(row, sources[row["base"]]) for row in data["rows"]]
    report = {"status": "independent_common_grammar_and_normal_forms_verified",
              "sources_sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                                 for p in (path, Path(__file__), ROOT/"scripts/validate_core_return_automaton.py")},
              "rows": rows,
              "scope": "Exact finite graph compression plus bounded arithmetic/word audits; all-width claims use the documented grammar proof.",
              "complete_source_graph_audit": "The prior independent full closure audit is hash-bound; this validator additionally reconstructs every edge of every useful state."}
    (ROOT/"results/shared_core_grammar_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps([{k: r[k] for k in ("base", "distinct_core_words_checked", "normal_forms_checked", "first_strict_subset_width")}
                      for r in rows]))


if __name__ == "__main__":
    main()
