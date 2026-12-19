"""Independent scalar audit of the all-width exterior return construction."""

from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

# Recheck the separately frozen all-index shadow identities. No return producer
# or package arithmetic is imported by this validator.
from scripts.validate_binary_zero_buffer import check_precision, check_symbolic


def reverse(value, width):
    assert type(value) is int and type(width) is int
    assert width >= 0 and 0 <= value < 2**width
    return int(format(value, f"0{width}b")[::-1], 2) if width else 0


def fraction(value):
    width = value.bit_length()
    return Fraction(reverse(value, width), 2**width)


def shadow(source):
    x, z = source
    total = fraction(x)+fraction(z)
    overflow = int(total >= 1)
    result = total/2**overflow
    width = result.denominator.bit_length()-1
    assert result.denominator == 2**width
    return (x+z, reverse(result.numerator, width)), overflow


def block(width, state, carry):
    x, y = state
    assert carry in (0, 1) and 0 <= x < 2**width and 2**(width-1) <= y < 2**width
    low_sum = x+reverse(y, width)
    high_sum = y+reverse(x, width)+carry
    overflow = int(high_sum >= 2**width)
    return (low_sum % 2**width, high_sum//2**overflow), overflow


def projection(state, width):
    x, z = state
    return x % 2**width, reverse(z % 2**width, width)


def validate_walk(walk):
    width, loops = walk["width"], walk["inserted_loops"]
    assert type(width) is int and width >= 7 and type(loops) is int and loops >= 0
    gap = 2*width-8+loops
    assert walk["double_gap"] == gap
    rows = walk["raw_steps"]
    assert len(rows) == 4*width-4+2*loops
    state, full = (6, 3*2**(width-2)), (6, 3)
    for index, row in enumerate(rows):
        if index < 4*width-8:
            assert row["part"] == "projected_shadow"
            target_full, overflow = shadow(full)
            carry = int(fraction(full[0]//2**width)+fraction(full[1]//2**width) >= 1)
            assert state == projection(full, width)
            expected_target = projection(target_full, width)
            assert row["carry"] == carry and row["overflow"] == overflow
            full = target_full
        else:
            tail_index = index-(4*width-8)
            if tail_index < 2*loops:
                label, carries = "gap_loop", (1, 0)
            elif tail_index < 2*loops+2:
                label, carries = "reset", (1, 1)
            else:
                label, carries = "recovery", (0, 0)
            assert row["part"] == label and row["carry"] == carries[tail_index % 2]
            expected_target = None
        target, overflow = block(width, state, row["carry"])
        assert row["source"] == list(state) and row["target"] == list(target)
        assert row["overflow"] == overflow
        if expected_target is not None:
            assert target == expected_target
        state = target
    b = 2**width
    assert full == (b*(6*b-3), 6*b-3)
    assert walk["shadow_terminal"] == list(full)
    assert projection(full, width) == (0, 3*b//4-1)
    assert state == (6, 3*b//4)
    assert "".join(str(row["overflow"]) for row in rows) == "110111011111"+"01"*gap
    return len(rows)


def audit_projection():
    cases, both_tail_carries = 0, set()
    for width in range(1, 7):
        for x in range(64):
            for z in range(1, 64, 2):
                target, expected = shadow((x, z))
                carry = int(fraction(x >> width)+fraction(z >> width) >= 1)
                result, overflow = block(width, projection((x, z), width), carry)
                assert result == projection(target, width) and overflow == expected
                both_tail_carries.add(carry)
                cases += 1
    assert both_tail_carries == {0, 1}
    return {"widths": list(range(1, 7)), "low_word_range": [0, 63],
            "odd_high_word_range": [1, 63], "cases": cases,
            "both_incoming_carries_exercised": True}


def audit_symbolic_reset():
    # Put B=4b. Coefficient pairs below represent a*b+c, for every b>=32.
    # Reversal of (B-3) = 1^(w-2)01 gives 10 1^(w-2) = 3b-1.
    k_high, j_high, middle_low = (3, -1), (3, 0), (4, -3)
    add = lambda a, b: (a[0]+b[0], a[1]+b[1])
    assert add(k_high, (0, 1)) == j_high
    assert add(middle_low, (0, 3)) == (4, 0)
    for last_carry in (0, 1):
        high_sum = add(add(j_high, k_high), (0, last_carry))
        assert high_sum == (6, last_carry-1)
        # Six b is even; floor((6b-1+h)/2)=3b-1+h for h in {0,1}.
        assert (high_sum[0]//2, high_sum[1]//2) == (3, last_carry-1)
        assert 6*32-1+last_carry >= 4*32
    assert add(j_high, j_high) == (6, 0)
    assert (6//2, 0) == j_high
    # Threshold signs have positive slopes, so these boundary checks hold
    # for all b>=32; low recovery 6 is smaller than B throughout the domain.
    assert 4-3 > 0 and (4-3)*32 > 0 and 6 < 4*32
    return {"domain": "w>=7; B=2^w=4b; b>=32",
            "K_loop_carries": [1, 0], "K_to_J_carries": [1, 1],
            "J_to_S_carries": [0, 0],
            "K": "(0,3B/4-1)", "J": "(0,3B/4)", "S": "(6,3B/4)"}


def depth(state, width):
    x, y = state
    radial_high = reverse(y, width)
    return next((i for i in range(width) if ((x ^ 6) | (radial_high ^ 3)) >> i & 1), width)


def audit_depth_cycle(record):
    assert record["width"] == 19 and record["start_buffer_depth"] == 8
    gap = record["double_gap"]
    assert gap == 7
    vertices = record["states"]
    labels = [1, 0, 1, 0, 1, 1]+[0]*gap
    assert len(vertices) == len(labels)+1 and vertices[0] == vertices[-1]
    assert vertices[0][:2] == [0, 0] and depth(vertices[0][2:], 19) == 8
    expected_controls = [[0, 0], [0, 1], [1, 0], [1, 1], [2, 0], [2, 1]]
    expected_controls += [[2, 2]]*gap+[[0, 0]]
    assert [v[:2] for v in vertices] == expected_controls
    for source, target, carries, first in zip(vertices, vertices[1:], record["pair_carries"], labels):
        intermediate, d0 = block(19, source[2:], carries[0])
        result, d1 = block(19, intermediate, carries[1])
        assert list(result) == target[2:] and (d0, d1) == (first, 1)
    frozen = json.loads(gzip.decompress((ROOT/"results/binary_three_cluster_product_probe.json.gz").read_bytes()))
    layer = frozen["layers"][-1]
    assert layer["width"] == 19
    states, retained = layer["states"], set(layer["retained_indices"])
    indexes = record["state_indices"]
    assert [states[i] for i in indexes] == vertices and all(i in retained for i in indexes)
    edges = {tuple(edge) for edge in layer["edges"]}
    assert all((a, b, first) in edges for a, b, first in zip(indexes, indexes[1:], labels))
    adjacency = defaultdict(list)
    for a, b, first in edges:
        if a in retained and b in retained:
            adjacency[a, first].append(b)
    sources = [i for i in retained if states[i][:2] == [0, 0] and depth(states[i][2:], 19) == 8]
    discovery = []
    for candidate_gap in range(4, 8):
        count = 0
        word = [1, 0, 1, 0, 1, 1]+[0]*candidate_gap
        for initial in sources:
            reached = {initial}
            for step, label in enumerate(word):
                following = {b for a in reached for b in adjacency[a, label]}
                if step >= 6:
                    following = ({initial} & following if step == len(word)-1 else
                                 {b for b in following if states[b][:2] == [2, 2]})
                reached = following
            count += initial in reached
        discovery.append({"gap": candidate_gap, "sources_checked": len(sources),
                          "one_segment_self_returns": count})
    assert record["bounded_discovery"] == discovery
    return {"width": 19, "repeated_start_depth": 8, "double_gap": gap,
            "raw_steps": 2*len(labels), "bounded_discovery": discovery,
            "scope": "Refutes forced strict depth increase in this finite local graph only."}


def audit_shortest_returns(rows):
    frozen = json.loads(gzip.decompress((ROOT/"results/binary_three_cluster_product_probe.json.gz").read_bytes()))
    actual = []
    for layer in frozen["layers"]:
        w = layer["width"]
        if w < 15:
            continue
        states, retained = layer["states"], set(layer["retained_indices"])
        start = states.index([0, 0, 6, 3*2**(w-2)])
        edges = defaultdict(set)
        for a, b, label in layer["edges"]:
            if a in retained and b in retained:
                edges[a, label].add(b)
        reached = {start}
        for label in (1, 0, 1, 0, 1, 1):
            reached = {b for a in reached for b in edges[a, label]}
        count, seen, gap = len(reached), set(reached), 0
        while start not in reached:
            gap += 1
            following = {b for a in reached for b in edges[a, 0]
                         if b == start or states[b][:2] == [2, 2]}
            reached = following-seen
            assert reached
            seen.update(reached)
        actual.append({"width": w, "prefix_targets": count, "shortest_recorded_gap": gap})
    assert rows == actual
    return actual


def verify_payload(payload):
    assert payload["schema"] == 1
    assert payload["theorem"] == {"minimum_width": 7, "minimum_constructed_gap": "2*w-8",
                                   "all_larger_gaps": True, "pair_prefix": "DADADD",
                                   "all_width_emptiness_obstruction": True}
    widths = list(range(7, 33))+[40, 64, 128, 256]
    assert [(row["width"], row["inserted_loops"]) for row in payload["walks"]] == [
        (width, loops) for width in widths for loops in (0, 1, 3)]
    prior_path = ROOT/"results/binary_zero_buffer_certificate.json"
    prior = json.loads(prior_path.read_text())
    for name, digest in prior["source_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest
    check_symbolic(prior)
    check_precision(prior)
    steps = sum(validate_walk(walk) for walk in payload["walks"])
    return {"status": "independent_binary_buffer_return_validation_passed",
            "frozen_all_index_shadow_and_prefix_rechecked": True,
            "projection": audit_projection(), "symbolic_reset": audit_symbolic_reset(),
            "sample_return_walks": len(payload["walks"]), "sample_raw_steps": steps,
            "finite_depth_cycle": audit_depth_cycle(payload["finite_depth_cycle"]),
            "saved_graph_shortest_shadow_returns": audit_shortest_returns(payload["shortest_shadow_returns_in_saved_graphs"]),
            "conclusion": "The stated arbitrary-carry normalized exterior graphs are nonempty at every finite width; their emptiness cannot prove the desired all-gap exclusion.",
            "limitation": "No actual integer realization, coherent recurrent infinite trajectory, or Lychrel existence is established."}


def main():
    path = ROOT/"results/binary_buffer_return_certificate.json"
    payload = json.loads(path.read_text())
    for name, digest in payload["source_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest
    result = verify_payload(payload)
    result["source_sha256"] = {
        "results/binary_buffer_return_certificate.json": sha256(path.read_bytes()).hexdigest(),
        "scripts/validate_binary_buffer_return.py": sha256(Path(__file__).read_bytes()).hexdigest()}
    (ROOT/"results/binary_buffer_return_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
