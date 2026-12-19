"""Focused independent review of terminal core-center streaming.

The reference edge/domain arithmetic uses the earlier independent Fraction
checker. Production and 256-carry routines are imported only as subjects
of selected comparisons. The complete width-17 search is not repeated.
"""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from validate_base2906_carry_structure import add, affine, edge, record, restrict, saved_domain, scale
from parametric_core_bases import Affine, Domain, odd_domain, transitions as all_carry_transitions
from parametric_core_recurrence import transitions as eliminated_transitions
from validate_terminal_core_layers import reconstruct_partition

ROOT = Path(__file__).resolve().parents[1]
INPUT = "results/terminal_core_layers_width17.json"


def reverse(number, base, width):
    result = 0
    for _ in range(width):
        number, digit = divmod(number, base)
        result = result*base+digit
    assert number == 0
    return result


def scalar(raw, base):
    a, c, denominator = raw
    result, remainder = divmod(a*base+c, denominator)
    assert remainder == 0
    return result


def state(raw):
    return affine(raw["low_digit"]), affine(raw["high_image_digit"]), tuple(raw["carries"])


def reference_odd(source, domain):
    p, t, bits = source
    middle = add(scale(2, t), (F(-bits[5]), F(bits[4])))
    center = add(scale(2, middle), scale(-1, p), (F(-bits[7]), F(bits[6])))
    if bits[0] != bits[1] or bits[2] != bits[3]:
        return None
    return restrict(domain, [middle], center)


def reference_edge(source, domain, nxt):
    p, t, old = source
    digits = edge(p, t, old, nxt)
    target_domain = restrict(domain, list(digits.values()))
    if target_domain is None:
        return None
    target = digits["low_core_digit"], digits["f_high"], nxt
    even = None
    if (nxt[:2] == (old[1], old[0]) and nxt[2:4] == (old[3], old[2])
            and nxt[4] == nxt[5] and nxt[6] == nxt[7]):
        even = restrict(target_domain, [], add(digits["low_core_digit"], scale(-1, digits["high_core_digit"])))
    return target, target_domain, digits["low_core_digit"], digits["high_core_digit"], even


def owner_state(source):
    p, t, bits = source
    return (Affine(*record(p)), Affine(*record(t)), *bits)


def plain_state(source):
    return affine(source[0].record()), affine(source[1].record()), tuple(source[2:])


def plain_edge(output):
    target, domain, low, high, even = output
    return (plain_state(target), saved_domain(domain.record()), affine(low.record()),
            affine(high.record()), saved_domain(even.record()) if even else None)


def positive_paths(payload):
    minimum, centers, selected = {}, [], set()
    initial = {
        (0, 1, 1, 0, 0, 1, 1, 0): ((F(0), F(0)), (F(1), F(-1))),
        (1, 1, 1, 0, 0, 1, 1, 0): ((F(1, 2), F(0)), (F(1), F(-1))),
        (1, 0, 0, 0, 1, 1, 1, 0): ((F(1, 4), F(1, 2)), (F(1, 2), F(-1))),
        (1, 0, 0, 1, 1, 1, 1, 0): ((F(1, 4), F(1, 2)), (F(1, 2), F(0))),
    }
    selected.update(((p, t, bits), (2, 4, 2, None)) for bits, (p, t) in initial.items())
    shortest = {}
    for row in payload["accepting_paths"]:
        base, width = row["integer_witness"]["base"], row["width"]
        if base not in shortest or width < shortest[base]["width"]:
            shortest[base] = row
    edge_count = 0
    for row in payload["accepting_paths"]:
        witness = row["integer_witness"]
        base, width, digits = witness["base"], row["width"], witness["digits_most_first"]
        assert base % 4 == 2 and base % 3 != 1
        assert saved_domain(row["base_domain"]) == (0, 1, base, base)
        assert width == len(digits) == witness["width"]
        assert [scalar(a, base) for a in row["affine_digits_most_first"]] == digits
        value = sum(d*base**i for i, d in enumerate(reversed(digits)))
        assert all(0 <= d < base for d in digits) and value == int(witness["value"])
        original = value
        for stage_index, length in enumerate((width, width+1)):
            central = value+base*reverse(value, base, length)+base-1-base**length
            assert 0 <= central < base**(length+1)
            value = central+reverse(central, base, length+1)+1
            assert 0 <= value < base**(length+1)
            assert witness["stages"][stage_index] == {"central_value": str(central), "image_value": str(value)}
        assert value == (base-1)*base**(width+1)+base*original

        path = [state(raw) for raw in row["symbolic_state_path"]]
        assert path[0][:2] == initial[path[0][2]]
        current, domain, highs = path[0], (2, 4, 2, None), []
        last = None
        for index, target in enumerate(path[1:]):
            if row is shortest[base] and index == len(path)-2:
                selected.add((current, domain))
            last = reference_edge(current, domain, target[2])
            assert last is not None and last[0] == target
            current, domain, low, high, even = last
            highs.append(high)
            edge_count += 1
        lows = [source[0] for source in path]
        if row["center_parity"] == "odd":
            accepted = reference_odd(current, domain)
            word = highs+lows[::-1]
            bits = current[2]
            center = add(scale(4, current[1]), scale(-1, current[0]),
                         (F(-2*bits[5]-bits[7]), F(2*bits[4]+bits[6])))
        else:
            assert last is not None
            accepted = last[4]
            word = highs+lows[-2::-1]
            center = add(last[2], scale(-1, last[3]))
        assert accepted == (0, 1, base, base)
        assert [record(a) for a in word] == row["affine_digits_most_first"]
        minimum[base] = min(minimum.get(base, width), width)
        if row is shortest[base] and base in (52866, 4073906):
            centers.append({"base": base, "width": width, "parity": row["center_parity"],
                            "center_equation_a_c_denominator": record(center)})
    assert sorted(centers, key=lambda r: r["base"]) == [
        {"base": 52866, "width": 16, "parity": "even", "center_equation_a_c_denominator": [-11, 581526, 262144]},
        {"base": 4073906, "width": 17, "parity": "odd", "center_equation_a_c_denominator": [-1, 4073906, 262144]},
    ]
    assert {str(base): width for base, width in sorted(minimum.items())} == payload["observed_bases_and_shortest_saved_widths"]
    return selected, {"integer_returns": len(payload["accepting_paths"]), "symbolic_path_edges": edge_count,
                      "minimum_widths_recovered_from_positive_paths": dict(sorted(minimum.items())),
                      "new_terminal_center_equations": sorted(centers, key=lambda row: row["base"])}


def selected_transition_controls(selected):
    outputs, total_edges = {}, 0
    for source, domain in selected:
        expected = []
        for nxt in product((0, 1), repeat=8):
            output = reference_edge(source, domain, nxt)
            if output is not None:
                expected.append(output)
        assert len(expected) == len(set(expected))
        for generator in (all_carry_transitions, eliminated_transitions):
            observed = [plain_edge(row) for row in generator(owner_state(source), Domain(*domain))]
            assert Counter(observed) == Counter(expected)
        accepted = odd_domain(owner_state(source), Domain(*domain))
        assert (saved_domain(accepted.record()) if accepted else None) == reference_odd(source, domain)
        outputs[source, domain] = expected
        total_edges += len(expected)
    checks = []
    for width, maximum in ((13, 17), (15, 16), (15, 17)):
        terminal = width+2 >= maximum
        next_states, counts = set(), Counter()
        edges = odd_queries = checksum = 0
        encode = lambda s, d: (record(s[0]), record(s[1]), list(s[2]),
            {"residue": d[0], "modulus": d[1], "minimum_base": d[2], "maximum_base": d[3]})
        domain_record = lambda d: None if d is None else {
            "residue": d[0], "modulus": d[1], "minimum_base": d[2], "maximum_base": d[3]}

        def accept(domain, n, parity):
            if domain is not None:
                assert domain[2] == domain[3]
                counts[domain[2], n, parity] += 1

        for source, domain in selected:
            accept(reference_odd(source, domain), width, "odd")
            for target, td, low, high, even in outputs[source, domain]:
                edges += 1
                accept(even, width+1, "even")
                if terminal:
                    odd = reference_odd(target, td) if width+2 <= maximum else None
                    if width+2 <= maximum:
                        odd_queries += 1
                        accept(odd, width+2, "odd")
                    encoded = json.dumps([encode(source, domain), encode(target, td), record(high),
                                          domain_record(even), domain_record(odd)], separators=(",", ":"))
                    checksum = (checksum+int.from_bytes(sha256(encoded.encode()).digest(), "big")) % 2**256
                else:
                    next_states.add((target, td))
        actual = reconstruct_partition(([(owner_state(s), Domain(*d)) for s, d in selected], width, maximum))
        following, accepted, edge_count, query_sum, n_odd, n_sources = actual
        assert {(plain_state(s), saved_domain(d.record())) for s, d in following} == next_states
        assert (accepted, edge_count, query_sum, n_odd, n_sources) == (counts, edges, checksum, odd_queries, len(selected))
        checks.append({"source_odd_width": width, "maximum_width": maximum,
                       "terminal": terminal, "edges": edges, "odd_target_queries": odd_queries,
                       "stored_target_states": len(next_states)})
    return {"selected_symbolic_sources": len(selected), "carry_assignments_checked": 256*len(selected),
            "nonempty_edge_domains": total_edges,
            "both_transition_implementations_match_fraction_reference": True,
            "streaming_partition_controls": checks,
            "scope": "Selected exact all-base domains; this does not repeat the global width-17 exclusion."}


def main():
    paths = (INPUT, "results/terminal_core_layers_validation.json")
    payload, validation = [json.loads((ROOT/path).read_text()) for path in paths]
    bindings = {}
    for report in (payload, validation):
        for name, expected in report["sources_sha256"].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
            bindings[name] = expected
    assert payload["maximum_core_width"] == 17 and payload["cap"] is None
    assert payload["minimum_widths_proved"] and payload["base_cutoff"] is None
    assert len(payload["layers"]) == len(validation["layers"]) == 8
    for actual, checked in zip(payload["layers"], validation["layers"]):
        assert actual["complete"] and actual["processed_sources"] == actual["symbolic_states"]
        assert actual["symbolic_states"] == checked["states_rebuilt"]
        assert actual["symbolic_edges"] == checked["edges_rebuilt"]
        assert actual["next_stored_states"] == checked["next_states_rebuilt"]
    assert payload["layers"][-1]["terminal_odd_center_queries"] == 1050805
    assert sum(row["symbolic_states"] for row in payload["layers"]) == 351821
    assert sum(row["symbolic_edges"] for row in payload["layers"]) == 1402622
    selected, positives = positive_paths(payload)
    controls = selected_transition_controls(selected)
    assert positives["integer_returns"] == 296 and positives["symbolic_path_edges"] == 1942
    result = {"schema": 1, "status": "independent_terminal_core_center_review_passed",
              "conceptual_findings": "No defect found in terminal streaming, exact state/domain merging, or the stated all-base bounded-width quantifier.",
              "positive_paths": positives, "selected_symbolic_controls": controls,
              "global_256_carry_reconstruction_rerun": False,
              "scope": "Review of the exact four-half-step core classification through width 17. Separate outer-shell and ordinary Lychrel-family proofs are outside this review."}
    for name in (*paths, "docs/terminal-core-centers.md", "docs/terminal-core-centers-review.md",
                 "scripts/review_terminal_core_centers.py", "scripts/validate_base2906_carry_structure.py",
                 "tests/test_terminal_core_layers.py", "docs/parametric-core-base-classification.md",
                 "docs/parametric-core-layers.md", "scripts/validate_parametric_core_bases.py",
                 "results/parametric_core_base_validation.json"):
        bindings[name] = sha256((ROOT/name).read_bytes()).hexdigest()
    result["source_sha256"] = dict(sorted(bindings.items()))
    output = ROOT/"results/terminal_core_centers_review.json"
    output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "bound_files": len(bindings),
                      "selected_sources": controls["selected_symbolic_sources"], "output": str(output)}))


if __name__ == "__main__":
    main()
