"""Independently audit finite block graphs and the uniform insertion induction.

This script imports no package implementation. Period edges are selected
by a separate trimming/Boolean-reachability routine. Every candidate
block extension and every affine transition is regenerated.
"""

from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def reverse_word(value, width):
    digits = []
    for _ in range(width):
        digits.append(value % 6)
        value //= 6
    answer = 0
    for digit in digits:
        answer = answer*6+digit
    return answer


def period_edges(vertices, edges):
    vertices = set(vertices)
    while True:
        active_edges = [edge for edge in edges if edge[0] in vertices and edge[1] in vertices]
        active = {edge[0] for edge in active_edges} & {edge[1] for edge in active_edges}
        if active == vertices:
            break
        vertices = active
    ordered = sorted(vertices)
    number = {state: i for i, state in enumerate(ordered)}
    targets = [set() for _ in ordered]
    for source, target, _, _ in active_edges:
        targets[number[source]].add(number[target])
    relation = [1 << i for i in range(len(ordered))]
    for _ in range(19):
        next_relation = []
        for neighbors in targets:
            row = 0
            for neighbor in neighbors:
                row |= relation[neighbor]
            next_relation.append(row)
        relation = next_relation
    kept = {edge for edge in active_edges if relation[number[edge[1]]] & (1 << number[edge[0]])}
    return {state for edge in kept for state in edge[:2]}, kept


def unpack(row):
    return set(map(tuple, row["states"])), {(tuple(s), tuple(t), d, h) for s, t, d, h in row["edges"]}


def affine_word(value, digit, low_width):
    scale = 6**low_width
    suffix, prefix = value % scale, value//scale
    if digit == 0:
        return prefix*scale, suffix
    assert digit == 5
    return (prefix+1)*scale, suffix-scale


def main():
    source = ROOT/"results/exterior_block_twenty_certificate.json"
    data = json.loads(source.read_text())
    assert (data["base"], data["period"], data["parameter_growth"]) == (6, 20, 10)
    graphs = data["graphs"]
    assert [row["width"] for row in graphs] == list(range(1, 15))
    upper = [[-3, 0, 0, 0, 0], [-2, -2, 0, 0, 0], [-1, -1, -1, 0, 0],
             [-1, 0, -1, -1, 0], [-1, 0, 0, 0, 0], [-2, 0, 0, 0, 0]]
    initial_vertices = {(x, y) for x in range(6) for y in range(1, 6)}
    initial_edges = set()
    for x, y in initial_vertices:
        for carry in (0, 1):
            delta = int(x+y+carry >= 6)
            target = ((x+y) % 6, 1 if delta else x+y+carry)
            slack = 1-2*delta+upper[x][y-1]-upper[target[0]][target[1]-1]
            assert slack >= 0
            if slack == 0:
                initial_edges.add(((x, y), target, delta, carry))
    old_states, old_edges = period_edges(initial_vertices, initial_edges)
    assert (old_states, old_edges) == unpack(graphs[0])
    finite_candidates = finite_edges = 0
    for width, row in enumerate(graphs[1:], start=2):
        old_modulus, modulus = 6**(width-1), 6**width
        vertices = {(low+a*old_modulus, 6*high+z)
                    for low, high in old_states for a in range(6) for z in range(6)}
        edges = set()
        for low, high in vertices:
            lower = (low+reverse_word(high, width)) % modulus
            for carry in (0, 1):
                total = high+reverse_word(low, width)+carry
                delta = int(total >= modulus)
                target = (lower, total//6 if delta else total)
                if target not in vertices:
                    continue
                projected_source = (low % old_modulus, high//6)
                projected_target = (target[0] % old_modulus, target[1]//6)
                projected_carry = (low//old_modulus+high % 6+carry)//6
                if (projected_source, projected_target, delta, projected_carry) in old_edges:
                    edges.add(((low, high), target, delta, carry))
        assert len(vertices) == row["candidate_states"] and len(edges) == row["candidate_edges"]
        old_states, old_edges = period_edges(vertices, edges)
        assert (old_states, old_edges) == unpack(row)
        assert len(old_states) == row["retained_states"] and len(old_edges) == row["retained_edges"]
        finite_candidates += len(vertices)
        finite_edges += len(edges)
    induction = data["symbolic_insertion_induction"]
    base_states, base_edges = unpack(graphs[11])
    next_states, next_edges = unpack(graphs[12])
    final_states, final_edges = unpack(graphs[13])
    classes = {(r["low_prefix_value"], r["high_prefix_value"]):
               (r["low_inserted_digit"], r["high_inserted_digit"])
               for r in induction["outer_prefix_classes"]}
    assert len(classes) == 6 and set(classes.values()) == {(0, 5), (5, 0)}
    def pair(state):
        return classes[state[0] % 6**6, state[1]//6**6]
    def embedded(state, n):
        a, z = pair(state)
        ax, cx = affine_word(state[0], a, 6)
        ay, cy = affine_word(state[1], z, 6)
        return ax*6**n+cx, ay*6**n+cy
    assert {embedded(s, 1) for s in base_states} == next_states
    assert {(embedded(s, 1), embedded(t, 1), d, h) for s, t, d, h in base_edges} == next_edges
    assert {embedded(s, 2) for s in base_states} == final_states
    assert {(embedded(s, 2), embedded(t, 2), d, h) for s, t, d, h in base_edges} == final_edges
    candidates, by_coefficients = [], {}
    for state in sorted(base_states):
        a, z = pair(state)
        for u in range(6):
            for v in range(6):
                value = state[0]+u*6**12, state[1]*6+v
                key = affine_word(value[0], a, 6)+affine_word(value[1], z, 7)
                assert key not in by_coefficients
                by_coefficients[key] = len(candidates)
                candidates.append((state, u, v, value, a, z, key))
    symbolic_edges = set()
    inequalities = 0
    output_constant_min = [0, 0]
    output_constant_max = [0, 0]
    for i, (state, u, v, value, a, z, coefficients) in enumerate(candidates):
        ax, cx, ay, cy = coefficients
        rx, sx = affine_word(reverse_word(value[0], 13), a, 7)
        ry, sy = affine_word(reverse_word(value[1], 13), z, 6)
        low_a, low_c = ax+ry, cx+sy
        for h in (0, 1):
            high_a, high_c = ay+rx, cy+sx+h
            low_q = (low_a*36+low_c)//(6**13*36)
            delta = (high_a*36+high_c)//(6**13*36)
            assert low_q in (0, 1) and delta in (0, 1)
            for slope, constant, quotient in ((low_a, low_c, low_q), (high_a, high_c, delta)):
                remainder_a = slope-quotient*6**13
                assert remainder_a >= 0 and 36*remainder_a+constant >= 0
                assert 6**13-remainder_a >= 0 and 36*(6**13-remainder_a)-constant > 0
                inequalities += 1
            if delta:
                assert high_a % 6 == 0
                target_key = low_a-low_q*6**13, low_c, high_a//6, high_c//6
            else:
                target_key = low_a-low_q*6**13, low_c, high_a, high_c
            assert target_key[0] % 6**6 == target_key[2] % 6**6 == 0
            for axis, constant in enumerate((target_key[1], target_key[3])):
                output_constant_min[axis] = min(output_constant_min[axis], constant)
                output_constant_max[axis] = max(output_constant_max[axis], constant)
            if target_key in by_coefficients:
                j = by_coefficients[target_key]
                projected_h = (u+v+h)//6
                if (state, candidates[j][0], delta, projected_h) in base_edges:
                    symbolic_edges.add((i, j, delta, h))
    for axis, position in enumerate((1, 3)):
        minimum = min(row[6][position] for row in candidates)
        maximum = max(row[6][position] for row in candidates)
        largest_gap = max(abs(output_constant_max[axis]-minimum), abs(output_constant_min[axis]-maximum))
        assert largest_gap < 3*6**7 < 36*6**6
    kept, kept_edges = period_edges(range(len(candidates)), symbolic_edges)
    assert {candidates[i][3] for i in kept} == next_states
    assert {(candidates[i][3], candidates[j][3], d, h) for i, j, d, h in kept_edges} == next_edges
    inverse = {embedded(state, 1): state for state in base_states}
    for i in kept:
        state = inverse[candidates[i][3]]
        a, z = pair(state)
        assert candidates[i][4:6] == (a, z)
        ax, cx = affine_word(state[0], a, 6)
        ay, cy = affine_word(state[1], z, 6)
        assert candidates[i][6] == (6*ax, cx, 6*ay, cy)
    assert len(candidates) == induction["candidate_templates"] == 48816
    assert len(symbolic_edges) == induction["symbolic_candidate_edges"] == 77328
    assert inequalities == induction["affine_carry_range_checks"] == 195264
    result = {
        "status": "independent_period_twenty_block_induction_audit_passed",
        "source_sha256": sha256(source.read_bytes()).hexdigest(),
        "complete_finite_block_graphs_verified": 14,
        "finite_lift_candidates_checked": finite_candidates,
        "finite_lift_edges_checked": finite_edges,
        "uniform_affine_candidate_templates_checked": len(candidates),
        "uniform_affine_candidate_edges_checked": len(symbolic_edges),
        "uniform_carry_range_checks": inequalities,
        "integer_affine_range_inequalities_checked": 4*inequalities,
        "unmatched_template_collision_bound_verified": True,
        "inductive_base_width_fourteen_verified": True,
        "all_block_widths_at_least_fourteen_covered": True,
        "period_twenty_one_run_exclusion_verified": True,
        "proof_document": "docs/exterior-block-period-twenty.md",
        "scope": "Base-six period twenty, growth ten: every finite boundary width; complementary repeated tails preclude a constant common bulk."}
    target = ROOT/"results/exterior_block_twenty_validation.json"
    target.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
