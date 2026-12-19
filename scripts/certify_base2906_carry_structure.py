"""Certify a focused carry-pattern comparison of bases 2906 and 1010.

The carry catalogue is exactly the saved width-eleven accepted paths plus
the two named minimum paths. The edit experiment fixes the 2906 initial
carry state, seven subsequent states, and at most five changed positions.
Neither experiment is an unrestricted all-width/base classification.
"""

from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
from parametric_core_bases import BASE, Domain, check_word, odd_domain, starts, transitions
from probe_core_carry_pumping import bitword, fixed_edge, follow, simple_cycles, state_record


def trace(path):
    state = next(s for s in starts() if s[2:] == path[0])
    domain, low, high = Domain(), [state[0]], []
    records = [{"state": state_record(state), "domain": domain.record()}]
    for bits in path[1:]:
        edge, failure = fixed_edge(state, domain, bits)
        if edge is None:
            return {"path": bitword(path), "states": records, "failure": failure}
        state, domain, l, h, _ = edge
        low.append(l)
        high.append(h)
        records.append({"state": state_record(state), "domain": domain.record()})
    center = 4*state[1]-state[0]+2*state[6]+state[8]-BASE*(2*state[7]+state[9])
    accepted = odd_domain(state, domain)
    result = {"path": bitword(path), "states": records, "center_equation": center.record(),
              "odd_accepted_domain": accepted.record() if accepted else None,
              "word_affines": [digit.record() for digit in high+low[::-1]]}
    if accepted:
        assert accepted.lower == accepted.upper
        result["integer_witness"] = check_word(accepted.lower, [x.value(accepted.lower) for x in high+low[::-1]])
    return result


def nearby(path, budget):
    state = next(s for s in starts() if s[2:] == path[0])
    frontier = [(state, Domain(), 0, [state])]
    layers = []
    for depth in range(1, len(path)):
        following = []
        for state, domain, changed, history in frontier:
            if changed == budget:
                edge, _ = fixed_edge(state, domain, path[depth])
                edges = [] if edge is None else [edge]
            else:
                edges = transitions(state, domain)
            for target, target_domain, *_ in edges:
                distance = changed+int(target[2:] != path[depth])
                if distance <= budget:
                    following.append((target, target_domain, distance, history+[target]))
        frontier = following
        digest = sha256()
        for state, domain, distance, history in frontier:
            item = [state_record(state), domain.record(), distance, bitword([s[2:] for s in history])]
            digest.update(json.dumps(item, sort_keys=True, separators=(",", ":")).encode()+b"\n")
        layers.append({"depth": depth, "states": len(frontier), "frontier_sha256": digest.hexdigest()})
    accepted = []
    for state, domain, distance, history in frontier:
        if odd_domain(state, domain):
            accepted.append({"changed_positions": distance, **trace([s[2:] for s in history])})
    return {"initial_carries": bitword(path[:1])[0], "width": 2*len(path)-1,
            "maximum_changed_positions": budget, "base_cutoff": None,
            "layers": layers, "accepted": accepted}


def main():
    source_paths = ("results/parametric_core_bases_width11.json", "results/extended_core_return_search.json",
                    "results/base2906_core_search.json")
    short, extended, newest = [json.loads((ROOT/p).read_text()) for p in source_paths]
    source_rows = {r["base"]: r for r in extended["rows"]}
    source_rows[2906] = newest["rows"][0]
    paths = {}
    for base in (1010, 2906):
        core = source_rows[base]["core"]
        paths[base] = [tuple(core["initial_state"][2:])]+[tuple(e[0][2:]) for e in core["folded_path"]]
    graph = defaultdict(set)
    original_edges = set()
    for row in short["accepting_paths"]:
        path = [tuple(s["carries"]) for s in row["symbolic_state_path"]]
        for u, v in zip(path, path[1:]):
            graph[u].add(v)
            graph[v]
            original_edges.add((u, v))
    additions = {}
    for base, path in paths.items():
        additions[str(base)] = [bitword((u, v)) for u, v in zip(path, path[1:]) if (u, v) not in original_edges]
        for u, v in zip(path, path[1:]):
            graph[u].add(v)
            graph[v]
    cycles = simple_cycles(graph)
    loop_tests = []
    path = paths[2906]
    for depth, bits in enumerate(path):
        for cycle in cycles:
            if bits not in cycle:
                continue
            offset = cycle.index(bits)
            rotated = cycle[offset:]+cycle[:offset]
            loop = rotated[1:]+rotated[:1]
            result = trace(path[:depth+1]+list(loop))
            assert "failure" in result
            loop_tests.append({"insertion_depth": depth, "loop": bitword(loop), "failed_first_traversal": result})
    splices = []
    for first, second in ((1010, 2906), (2906, 1010)):
        p, q = paths[first], paths[second]
        for i, bits in enumerate(p):
            for j, target_bits in enumerate(q):
                if bits == target_bits:
                    result = trace(p[:i+1]+q[j+1:])
                    assert "failure" in result
                    splices.append({"prefix_base": first, "prefix_depth": i,
                                    "suffix_base": second, "suffix_depth": j, "trace": result})
    p = paths[1010]
    loop1010 = [{"repetitions": n, "trace": trace(p[:4]+p[4:6]*n+p[6:])} for n in (0, 1, 2)]
    assert ["failure" not in r["trace"] for r in loop1010] == [False, True, False]
    result = {"scope": "Exact fixed-carry traces, a specified finite carry catalogue, and bounded-position edits at width fifteen.",
              "source_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in source_paths},
              "symbolic_traces": {str(base): trace(path) for base, path in paths.items()},
              "base2906_odd_prefixes": [dict(depth=i, trace=trace(path[:i+1]))
                                        for i in range(1, len(path))
                                        if path[i][0] == path[i][1] and path[i][2] == path[i][3]],
              "catalogue": {"vertices": bitword(sorted(graph)),
                            "edges": [bitword((u, v)) for u in sorted(graph) for v in sorted(graph[u])],
                            "simple_cycles": [bitword(c) for c in cycles], "added_edges": additions},
              "base2906_closed_excursions": loop_tests, "cross_splices": splices,
              "base1010_two_cycle_repetitions": loop1010,
              "carry_edit_ball": nearby(paths[2906], 5)}
    output = ROOT/"results/base2906_carry_structure.json"
    output.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print("catalogue", len(graph), len(result["catalogue"]["edges"]), "cycles", len(cycles))
    print("edit-ball accepted", [(r["integer_witness"]["base"], r["changed_positions"])
                                 for r in result["carry_edit_ball"]["accepted"]])


if __name__ == "__main__":
    main()
