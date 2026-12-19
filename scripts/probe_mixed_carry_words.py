"""Exact all-base search for mixed simple-cycle words at frozen carry anchors.

A mixed word uses at least two distinct simple cycles, all rooted at the
same insertion vertex. Prefixes and suffixes come from the frozen width-15
accepted paths. This changes the cycle language, rather than increasing a
single-cycle repetition bound. Search caps are checked between whole layers.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import gzip
import json
from pathlib import Path

from parametric_core_bases import BASE, Domain, odd_domain, starts
from probe_core_carry_pumping import bitword, fixed_edge, simple_cycles, state_record

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "results/parametric_core_layers_width15.json"
AUDIT = "results/mixed_carry_words_audit.json.gz"
MAX_CYCLES = 8
FRONTIER_NEXT_LAYER_CAP = 2000
EDGE_NEXT_LAYER_CAP = 50000


def order_witness(cycles):
    """Formal affine maps of two rooted cycles; feasibility is separate."""
    root = tuple(map(int, "00110011"))
    add = lambda *rows: tuple(sum(values) for values in zip(*rows))
    scale = lambda coefficient, row: tuple(coefficient*v for v in row)
    base, one = (F(0), F(0), F(1), F(0)), (F(0), F(0), F(0), F(1))
    matrices = {}
    for label, indices in (("A", (971,)), ("B", (894,)), ("AB", (971, 894)), ("BA", (894, 971))):
        p, t, old = (F(1), F(0), F(0), F(0)), (F(0), F(1), F(0), F(0)), root
        for ci in indices:
            cycle = cycles[ci]
            offset = cycle.index(root)
            for new in cycle[offset+1:]+cycle[:offset+1]:
                cl, cr, dl, dr, el, er, hl, hr = old
                cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
                sy = add(p, scale(-hl, one), scale(hnl, base))
                high = add(sy, scale(hnr, one), scale(-hr, base))
                low = scale(F(1, 4), add(sy, scale(-4, high), scale(-2, t),
                    scale(2*(cnl+cr+dnl)+enl+er, base),
                    scale(-2*(cl+cnr+dl)-el-enr, one)))
                p, t = low, add(scale(2, low), scale(2, high),
                    scale(cl+cnr+dnr, one), scale(-cnl-cr-dr, base))
                old = new
        matrices[label] = (p, t)
    difference = [add(a, scale(-1, b)) for a, b in zip(matrices["AB"], matrices["BA"])]
    assert difference == [(0, 0, F(2231, 4096), F(-32339, 16384)),
                          (0, 0, F(307, 2048), F(-27583, 8192))]
    assert 8924*27583-1228*32339 == 206438400 != 0
    return {"root": "00110011", "cycle_indices": {"A": 971, "B": 894},
            "coordinate_order": ["p", "t", "b", "1"],
            "maps": {label: [list(map(str, row)) for row in matrix] for label, matrix in matrices.items()},
            "AB_minus_BA": [list(map(str, row)) for row in difference],
            "simultaneous_zero_resultant": 206438400,
            "scope": "Formal affine maps do not commute for any base; no joint digit feasibility is asserted."}


def inventory(source):
    graph, anchors = defaultdict(set), {}
    for ri, row in enumerate(source["accepting_paths"]):
        path = tuple(tuple(state["carries"]) for state in row["symbolic_state_path"])
        for old, new in zip(path, path[1:]):
            graph[old].add(new)
            graph[new]
        # Preserve the last edge of an even center inside the fixed suffix.
        for depth in range(len(path)-(row["center_parity"] == "even")):
            key = path[:depth+1], path[depth+1:], row["center_parity"]
            anchors[key] = ri, depth
    prefixes = sorted({key[0] for key in anchors})
    prefix_ids = {prefix: index for index, prefix in enumerate(prefixes)}
    anchor_rows, by_prefix = [], defaultdict(list)
    for (prefix, suffix, parity), (ri, depth) in sorted(anchors.items()):
        anchor_id = len(anchor_rows)
        row = {"prefix_id": prefix_ids[prefix], "suffix": bitword(suffix),
               "parity": parity, "source_row": ri, "insertion_depth": depth}
        anchor_rows.append(row)
        by_prefix[row["prefix_id"]].append((anchor_id, suffix, parity))
    cycles = simple_cycles(graph)
    rooted = defaultdict(list)
    for ci, cycle in enumerate(cycles):
        for offset, vertex in enumerate(cycle):
            rotated = cycle[offset:]+cycle[:offset]
            rooted[vertex].append((ci, rotated[1:]+rotated[:1]))
    return graph, prefixes, anchor_rows, by_prefix, cycles, rooted


def main():
    source = json.loads((ROOT/SOURCE).read_text())
    graph, prefixes, anchors, by_prefix, cycles, rooted = inventory(source)
    edges = []

    @lru_cache(None)
    def edge(state, domain, bits):
        output, failure = fixed_edge(state, domain, bits)
        row = {"source_state": state_record(state), "source_domain": domain.record(),
               "next_carries": list(bits)}
        if output is None:
            row["failure"] = failure
        else:
            target, td, low, high, even = output
            row["output"] = {"state": state_record(target), "domain": td.record(),
                             "low": low.record(), "high": high.record(),
                             "even_domain": even.record() if even else None}
        edges.append(row)
        return output

    @lru_cache(None)
    def walk(state, domain, word):
        last = None
        for bits in word:
            last = edge(state, domain, bits)
            if last is None:
                return None
            state, domain = last[:2]
        return state, domain, last[4] if last else None

    front, saved_layers, layers = {}, [], []
    controls = []
    for pid, prefix in enumerate(prefixes):
        initial = next(state for state in starts() if state[2:] == prefix[0])
        state, domain, _ = walk(initial, Domain(), prefix[1:])
        front[pid] = [(state, domain, ())]
        for anchor_id, suffix, parity in by_prefix[pid]:
            final, fd, even = walk(state, domain, suffix)
            accepted = odd_domain(final, fd) if parity == "odd" else even
            original = source["accepting_paths"][anchors[anchor_id]["source_row"]]
            assert accepted is not None and accepted.lower == accepted.upper
            assert accepted.lower == original["base_domain"]["minimum_base"]
            controls.append([anchor_id, accepted.lower])

    stop = {"reason": "maximum_cycle_count", "completed_cycle_count": 0}
    accepted = []
    for depth in range(1, MAX_CYCLES+1):
        following, saved, suffix_checks = {}, [], []
        status = Counter()
        for pid, rows in sorted(front.items()):
            out = []
            for state, domain, sequence in rows:
                for ci, loop in rooted[prefixes[pid][-1]]:
                    result = walk(state, domain, loop)
                    if result is None:
                        continue
                    target, td, _ = result
                    word = sequence+(ci,)
                    out.append((target, td, word))
                    saved.append({"prefix_id": pid, "cycle_word": list(word),
                                  "state": state_record(target), "domain": td.record()})
                    if len(set(word)) < 2:
                        continue
                    status["mixed_prefix_words"] += 1
                    for anchor_id, suffix, parity in by_prefix[pid]:
                        ending = walk(target, td, suffix)
                        if ending is None:
                            reason, center, center_domain = "suffix_digit_or_carry_failure", None, None
                        else:
                            final, fd, even = ending
                            if parity == "odd":
                                p, t, cl, cr, dl, dr, el, er, hl, hr = final
                                center = 4*t-p+2*el+hl
                                center = center-BASE*(2*er+hr)
                                center_domain = odd_domain(final, fd)
                                reason = ("odd_center_carry_mismatch" if cl != cr or dl != dr
                                          else "odd_center_domain_empty")
                            else:
                                center, center_domain = None, even
                                reason = "even_center_domain_empty"
                            if center_domain is not None:
                                reason = "accepted"
                                accepted.append({"anchor_id": anchor_id, "cycle_word": list(word),
                                                 "base_domain": center_domain.record()})
                        status[reason] += 1
                        suffix_checks.append({"anchor_id": anchor_id, "cycle_word": list(word),
                                              "status": reason,
                                              "center_equation": center.record() if center is not None else None})
            if out:
                following[pid] = out
        feasible = sum(map(len, following.values()))
        theoretical = sum(len(rooted[prefixes[row["prefix_id"]][-1]])**depth
                          -len(rooted[prefixes[row["prefix_id"]][-1]]) for row in anchors)
        layer = {"cycle_count": depth, "formal_mixed_templates": theoretical,
                 "feasible_prefix_words": feasible, "mixed_prefix_words": status["mixed_prefix_words"],
                 "mixed_suffix_checks": len(suffix_checks), "suffix_status_counts": {
                     key: value for key, value in sorted(status.items()) if key != "mixed_prefix_words"},
                 "distinct_edge_queries_so_far": len(edges)}
        layers.append(layer)
        saved_layers.append({"cycle_count": depth, "frontier": saved, "suffix_checks": suffix_checks})
        print(json.dumps(layer), flush=True)
        front = following
        stop["completed_cycle_count"] = depth
        if feasible > FRONTIER_NEXT_LAYER_CAP:
            stop.update(reason="frontier_next_layer_cap", observed=feasible,
                        cap=FRONTIER_NEXT_LAYER_CAP, next_cycle_count=depth+1)
            break
        if len(edges) > EDGE_NEXT_LAYER_CAP:
            stop.update(reason="edge_next_layer_cap", observed=len(edges),
                        cap=EDGE_NEXT_LAYER_CAP, next_cycle_count=depth+1)
            break

    audit = {"edge_cases": edges, "layers": saved_layers, "zero_insertion_controls": controls}
    (ROOT/AUDIT).write_bytes(gzip.compress(
        json.dumps(audit, separators=(",", ":")).encode()+b"\n", mtime=0))
    names = [SOURCE, "scripts/parametric_core_bases.py", "scripts/probe_core_carry_pumping.py",
             "scripts/probe_mixed_carry_words.py", "scripts/validate_mixed_carry_words.py",
             "docs/mixed-carry-words.md", AUDIT]
    report = {"schema": 1, "status": "complete_layers_with_no_mixed_acceptances" if not accepted else "mixed_acceptances_found",
              "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names},
              "catalogue": {"source_paths": len(source["accepting_paths"]),
                            "vertices": bitword(sorted(graph)),
                            "edges": [bitword((u, v)) for u in sorted(graph) for v in sorted(graph[u])],
                            "simple_cycles": [bitword(cycle) for cycle in cycles]},
              "prefixes": [bitword(prefix) for prefix in prefixes], "anchors": anchors,
              "order_dependence_witness": order_witness(cycles),
              "layers": layers, "accepted": accepted, "stop": stop,
              "limits": {"maximum_cycle_count": MAX_CYCLES,
                         "frontier_next_layer_cap": FRONTIER_NEXT_LAYER_CAP,
                         "edge_next_layer_cap": EDGE_NEXT_LAYER_CAP,
                         "cap_check_timing": "after each complete layer; no partial layers retained"},
              "distinct_edge_queries": len(edges), "cached_walk_queries": walk.cache_info().misses,
              "compact_audit": AUDIT,
              "scope": "All integer bases for mixed words in rooted simple cycles at one frozen anchor, for every completed cycle-count layer only. No arbitrary-length, nested-cycle, alternative-prefix, or alternative-suffix exclusion.",
              "base_cutoff": None, "new_accepting_base_found": bool(accepted)}
    path = ROOT/"results/mixed_carry_words.json"
    path.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"output": str(path), "stop": stop, "acceptances": len(accepted)}))


if __name__ == "__main__":
    main()
