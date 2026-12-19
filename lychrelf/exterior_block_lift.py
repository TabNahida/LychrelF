"""Exact endpoint-block lifts and a symbolic period-twenty insertion test.

Block graphs preserve all closed walks of a specified temporal period.
The insertion certificate proves stabilization for arbitrary block width;
finite agreement of graph sizes alone is not used as a proof.
"""

from collections import defaultdict

from .exterior_equality import exterior_critical_components


def reverse_fixed(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = result*base+digit
    return result


def block_transition(base, width, state, carry):
    low, high = state
    modulus = base**width
    bottom = low+reverse_fixed(high, base, width)
    top = high+reverse_fixed(low, base, width)+carry
    overflow = int(top >= modulus)
    target = (bottom % modulus, top//base if overflow else top)
    return (state, target, overflow, carry)


def cyclic_edges(states, edges):
    """Remove edges between strongly connected components (iterative DFS)."""
    states = sorted(states)
    outgoing = {state: [] for state in states}
    incoming = {state: [] for state in states}
    for source, target, _, _ in edges:
        outgoing[source].append(target)
        incoming[target].append(source)
    seen, order = set(), []
    for start in states:
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, iter(outgoing[start]))]
        while stack:
            state, iterator = stack[-1]
            target = next(iterator, None)
            if target is None:
                order.append(state)
                stack.pop()
            elif target not in seen:
                seen.add(target)
                stack.append((target, iter(outgoing[target])))
    assigned, component_id = {}, 0
    for start in reversed(order):
        if start in assigned:
            continue
        assigned[start] = component_id
        pending = [start]
        while pending:
            for predecessor in incoming[pending.pop()]:
                if predecessor not in assigned:
                    assigned[predecessor] = component_id
                    pending.append(predecessor)
        component_id += 1
    retained = [edge for edge in edges if assigned[edge[0]] == assigned[edge[1]]]
    return {state for edge in retained for state in edge[:2]}, retained


def period_edge_core(states, edges, period):
    """Retain exactly the edges occurring in a closed walk of length period."""
    states, edges = cyclic_edges(states, edges)
    states = sorted(states)
    indexes = {state: index for index, state in enumerate(states)}
    outgoing = [set() for _ in states]
    for source, target, _, _ in edges:
        outgoing[indexes[source]].add(indexes[target])
    reachable = [1 << index for index in range(len(states))]
    for _ in range(period-1):
        following = []
        for targets in outgoing:
            bits = 0
            for target in targets:
                bits |= reachable[target]
            following.append(bits)
        reachable = following
    retained = [edge for edge in edges
                if reachable[indexes[edge[1]]] >> indexes[edge[0]] & 1]
    return {state for edge in retained for state in edge[:2]}, sorted(retained)


def lift_block_graph(base, width, previous_states, previous_edges, period):
    """Lift every exterior block by one paired digit, then prune exact p-cycles."""
    old_modulus, modulus = base**(width-1), base**width
    candidates = {(x+a*old_modulus, base*y+z)
                  for x, y in previous_states for a in range(base) for z in range(base)}
    previous_edges = set(previous_edges)
    edges = []
    for state in sorted(candidates):
        low, high = state
        for carry in (0, 1):
            edge = block_transition(base, width, state, carry)
            _, target, overflow, _ = edge
            if target not in candidates:
                continue
            source_projection = (low % old_modulus, high//base)
            target_projection = (target[0] % old_modulus, target[1]//base)
            projected_carry = (low//old_modulus+high % base+carry)//base
            if (source_projection, target_projection, overflow, projected_carry) in previous_edges:
                edges.append(edge)
    states, retained = period_edge_core(candidates, edges, period)
    return {"width": width, "candidate_states": len(candidates),
            "candidate_edges": len(edges), "states": sorted(states), "edges": retained,
            "retained_states": len(states), "retained_edges": len(retained)}


def base_six_period_twenty_block_profile(max_width=14):
    critical = exterior_critical_components(6, -2, 1)
    edges = [(e["source"], e["target"], e["overflow"], e["interior_high_carry"])
             for component in critical["cyclic_components"] for e in component["edges"]]
    states = {state for edge in edges for state in edge[:2]}
    states, edges = period_edge_core(states, edges, 20)
    rows = [{"width": 1, "candidate_states": 10, "candidate_edges": 17,
             "states": sorted(states), "edges": edges,
             "retained_states": len(states), "retained_edges": len(edges)}]
    for width in range(2, max_width+1):
        row = lift_block_graph(6, width, states, edges, 20)
        rows.append(row)
        states, edges = set(row["states"]), row["edges"]
    return rows


def insert_pair(state, width, depth, low_digit, high_digit):
    low, high = state
    low_scale, high_scale = 6**depth, 6**(width-depth)
    return (low % low_scale+low_digit*low_scale+(low//low_scale)*6*low_scale,
            high % high_scale+high_digit*high_scale+(high//high_scale)*6*high_scale)


def discover_insertion(graph, next_graph, depth=6):
    """Match complementary digit insertion; this discovery is not the induction."""
    width = graph["width"]
    targets = set(next_graph["states"])
    mapping, classes = {}, defaultdict(set)
    for state in graph["states"]:
        matches = [(insert_pair(state, width, depth, digit, 5-digit), digit, 5-digit)
                   for digit in (0, 5)
                   if insert_pair(state, width, depth, digit, 5-digit) in targets]
        assert len(matches) == 1
        mapping[state] = matches[0]
        classes[state[0] % 6**depth, state[1]//6**(width-depth)].add(matches[0][1:])
    assert {value[0] for value in mapping.values()} == targets
    assert {(mapping[s][0], mapping[t][0], d, h) for s, t, d, h in graph["edges"]} == set(next_graph["edges"])
    assert all(len(choices) == 1 for choices in classes.values())
    return mapping, {key: next(iter(choices)) for key, choices in classes.items()}


def inserted_word_coefficients(value, digit, low_depth):
    """Integer A,C for inserting n copies of digit 0 or 5: A*6**n+C."""
    assert digit in (0, 5)
    scale, unit = 6**low_depth, digit//5
    return ((value//scale+unit)*scale, value % scale-unit*scale)


def certify_complementary_insertion(graph, next_graph, base_case_graph, depth=6):
    """Prove the entire lift/filter step is invariant for n >= 2 insertions.

    All candidate vertices and edges are handled as affine polynomials in
    Q=6**n. Carry ranges are proved on Q>=36. A coefficient-lattice bound
    excludes accidental numeric coincidences with unmatched templates.
    """
    assert graph["width"] == 12 and next_graph["width"] == 13 and base_case_graph["width"] == 14
    mapping, classes = discover_insertion(graph, next_graph, depth)
    width, old_modulus = 13, 6**12
    q_min = 36
    candidates, indexes = [], {}
    for state in graph["states"]:
        low, high = state
        _, a, z = mapping[state]
        for u in range(6):
            for v in range(6):
                value = (low+u*old_modulus, high*6+v)
                coefficients = (inserted_word_coefficients(value[0], a, depth)
                                +inserted_word_coefficients(value[1], z, width-depth))
                assert coefficients not in indexes
                indexes[coefficients] = len(candidates)
                candidates.append((state, u, v, value, a, z, coefficients))
    previous_edges = set(graph["edges"])
    raw_edges, range_checks = [], 0
    for index, (state, u, v, value, a, z, coefficients) in enumerate(candidates):
        ax, cx, ay, cy = coefficients
        arx, crx = inserted_word_coefficients(reverse_fixed(value[0], 6, width), a, width-depth)
        ary, cry = inserted_word_coefficients(reverse_fixed(value[1], 6, width), z, depth)
        low_a, low_c = ax+ary, cx+cry
        for carry in (0, 1):
            high_a, high_c = ay+arx, cy+crx+carry
            modulus = 6**width
            low_carry = (low_a*q_min+low_c)//(modulus*q_min)
            overflow = (high_a*q_min+high_c)//(modulus*q_min)
            assert low_carry in (0, 1) and overflow in (0, 1)
            for coefficient, constant, quotient in ((low_a, low_c, low_carry),
                                                   (high_a, high_c, overflow)):
                slope = coefficient-quotient*modulus
                assert slope >= 0 and slope*q_min+constant >= 0
                assert modulus-slope >= 0 and (modulus-slope)*q_min-constant > 0
                range_checks += 1
            if overflow:
                assert high_a % 6 == 0
                target = (low_a-low_carry*modulus, low_c, high_a//6, high_c//6)
            else:
                target = (low_a-low_carry*modulus, low_c, high_a, high_c)
            # With Q>=36, output and candidate coefficients lie on a
            # 6**6 lattice, while constant differences are <3*6**7.
            # Their numeric values can coincide only if coefficients do.
            assert target[0] % 6**6 == target[2] % 6**6 == 0
            assert -2*6**6 <= target[1] < 2*6**6
            assert -2*6**7 <= target[3] < 2*6**7
            if target not in indexes:
                continue
            target_index = indexes[target]
            parent_target = candidates[target_index][0]
            projected_carry = (u+v+carry)//6
            if (state, parent_target, overflow, projected_carry) in previous_edges:
                raw_edges.append((index, target_index, overflow, carry))
    retained_indexes, retained_edges = period_edge_core(range(len(candidates)), raw_edges, 20)
    retained_values = {candidates[index][3] for index in retained_indexes}
    assert retained_values == set(next_graph["states"])
    assert {(candidates[s][3], candidates[t][3], d, h) for s, t, d, h in retained_edges} == set(next_graph["edges"])
    inverse_mapping = {value[0]: state for state, value in mapping.items()}
    for index in retained_indexes:
        _, _, _, value, a, z, coefficients = candidates[index]
        original = inverse_mapping[value]
        assert mapping[original][1:] == (a, z)
        original_coefficients = (inserted_word_coefficients(original[0], a, depth)
                                 +inserted_word_coefficients(original[1], z, 12-depth))
        assert coefficients == (6*original_coefficients[0], original_coefficients[1],
                                6*original_coefficients[2], original_coefficients[3])
    # The inductive regime starts at width fourteen, n=2, independently
    # obtained by ordinary integer lifting before symbolic stabilization.
    def embed(state, n):
        _, a, z = mapping[state]
        ax, cx = inserted_word_coefficients(state[0], a, depth)
        ay, cy = inserted_word_coefficients(state[1], z, 12-depth)
        return ax*6**n+cx, ay*6**n+cy
    assert {embed(state, 2) for state in graph["states"]} == set(base_case_graph["states"])
    assert {(embed(s, 2), embed(t, 2), d, h) for s, t, d, h in graph["edges"]} == set(base_case_graph["edges"])
    return {
        "status": "symbolic_complementary_insertion_induction_verified",
        "template_width": 12, "insertion_depth_from_each_end": depth,
        "minimum_inserted_run_length": 2, "minimum_block_width": 14,
        "template_states": len(graph["states"]), "template_edges": len(graph["edges"]),
        "candidate_templates": len(candidates), "symbolic_candidate_edges": len(raw_edges),
        "affine_carry_range_checks": range_checks,
        "coefficient_lattice_spacing": 6**6, "strict_constant_difference_bound": 3*6**7,
        "minimum_parameter_power": q_min,
        "outer_prefix_classes": [{"low_prefix_value": key[0], "high_prefix_value": key[1],
                                   "low_inserted_digit": digits[0], "high_inserted_digit": digits[1]}
                                  for key, digits in sorted(classes.items())],
        "all_inserted_pairs_are_distinct_complementary_extremes": True,
        "all_block_widths_at_least_fourteen_covered": True,
        "proof_document": "docs/exterior-block-period-twenty.md"}
