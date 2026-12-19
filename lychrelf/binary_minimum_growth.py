"""An exact all-width exterior classification for alternating binary overflow."""

from fractions import Fraction

from .exterior_block_lift import block_transition, cyclic_edges


# Each word is prefix + fill^(m-len(prefix)-len(suffix)) + suffix.
# The coefficient coordinate is P=2^(m-2), with m>=4.
WORD_FORMS = (
    (0, ("", 0, ""), ("10", 1, "")),
    (0, ("1", 0, ""), ("10", 1, "")),
    (0, ("11", 0, ""), ("10", 1, "0")),
    (1, ("00", 1, "01"), ("11", 0, "1")),
    (1, ("0", 1, "01"), ("11", 0, "")),
    (1, ("", 1, "01"), ("11", 0, "")),
)
TEMPLATE_EDGES = ((0, 5, 0, 1), (1, 4, 0, 0), (2, 3, 0, 0),
                  (3, 2, 1, 0), (4, 1, 1, 0), (4, 1, 1, 1), (5, 0, 1, 0))


def word_coefficients(form):
    prefix, fill, suffix = form
    prefix_value = int(prefix, 2) if prefix else 0
    suffix_value = int(suffix, 2) if suffix else 0
    coefficient = Fraction(prefix_value+fill)*Fraction(2)**(2-len(prefix))
    assert coefficient.denominator == 1
    return int(coefficient), suffix_value-fill*2**len(suffix)


def template_coefficients():
    return [(phase, *word_coefficients(low), *word_coefficients(high))
            for phase, low, high in WORD_FORMS]


def reversal_coefficients():
    def reverse(form):
        prefix, fill, suffix = form
        return suffix[::-1], fill, prefix[::-1]
    return [(*word_coefficients(reverse(low)), *word_coefficients(reverse(high)))
            for _, low, high in WORD_FORMS]


def template_states(width):
    if width < 4:
        raise ValueError("the six-state formula applies at width at least four")
    scale = 2**(width-2)
    return [(phase, ax*scale+cx, ay*scale+cy)
            for phase, ax, cx, ay, cy in template_coefficients()]


def complete_alternating_core(width):
    states = {(phase, x, y) for phase in (0, 1) for x in range(2**width)
              for y in range(2**(width-1), 2**width)}
    edges = []
    for phase, x, y in sorted(states):
        for carry in (0, 1):
            _, (x1, y1), delta, _ = block_transition(2, width, (x, y), carry)
            if delta == phase:
                edges.append(((phase, x, y), (1-phase, x1, y1), delta, carry))
    count, edge_count = len(states), len(edges)
    states, edges = cyclic_edges(states, edges)
    return {"width": width, "complete_vertices": count, "complete_edges": edge_count,
            "states": sorted(states), "edges": sorted(edges)}


def universal_lift_certificate():
    """Prove the complete lift is identical for every P=2^(m-2)>=4.

    Quotient inequalities are affine on P>=4. Candidate equality is
    decided symbolically, including every possible isolated coincidence.
    """
    forms, reversals = template_coefficients(), reversal_coefficients()
    candidates = {(i, a, z): (phase, ax+4*a, cx, 2*ay, 2*cy+z)
                  for i, (phase, ax, cx, ay, cy) in enumerate(forms)
                  for a in (0, 1) for z in (0, 1)}
    raw_edges, ranges, isolated = [], [], []
    for source, (phase, ax, cx, ay, cy) in candidates.items():
        i, a, z = source
        rx, rcx, ry, rcy = reversals[i]
        for carry in (0, 1):
            bottom = ax+4*z+ry, cx+rcy
            top = ay+2*rx, cy+2*rcx+a+carry
            quotients = []
            for label, (slope, constant) in (("bottom", bottom), ("top", top)):
                quotient = (4*slope+constant)//32
                remainder_slope = slope-8*quotient
                assert quotient in (0, 1)
                assert remainder_slope >= 0 and 4*remainder_slope+constant >= 0
                assert 8-remainder_slope >= 0 and 4*(8-remainder_slope)-constant > 0
                ranges.append({"source": source, "incoming_carry": carry, "column": label,
                               "slope": slope, "constant": constant, "quotient": quotient})
                quotients.append(quotient)
            low_carry, delta = quotients
            if delta != phase:
                continue
            projected_carry = (a+z+carry)//2
            parent_targets = {j for ii, j, dd, q in TEMPLATE_EDGES
                              if (ii, dd, q) == (i, delta, projected_carry)}
            if not parent_targets:
                continue
            assert len(parent_targets) == 1
            parent_target = next(iter(parent_targets))
            assert top[0] % 2 == 0
            target = (1-phase, bottom[0]-8*low_carry, bottom[1],
                      top[0]//2 if delta else top[0], top[1]//2 if delta else top[1])
            for candidate, coefficients in candidates.items():
                if candidate[0] != parent_target:
                    continue
                equations = ((target[1]-coefficients[1], target[2]-coefficients[2]),
                             (target[3]-coefficients[3], target[4]-coefficients[4]))
                if any(not slope and constant for slope, constant in equations):
                    continue
                roots = {Fraction(-constant, slope) for slope, constant in equations if slope}
                if len(roots) > 1:
                    continue
                if not roots:
                    raw_edges.append((source, candidate, delta, carry))
                elif next(iter(roots)) >= 4:
                    isolated.append((source, candidate, delta, carry, str(next(iter(roots)))))
    assert not isolated
    states, kept = cyclic_edges(candidates, raw_edges)
    mapping = {}
    for j, (phase, ax, cx, ay, cy) in enumerate(forms):
        following = (phase, 2*ax, cx, 2*ay, cy)
        choices = [state for state, coefficients in candidates.items() if coefficients == following]
        assert len(choices) == 1
        mapping[j] = choices[0]
    assert set(mapping.values()) == states
    expected = {(mapping[s], mapping[t], delta, carry) for s, t, delta, carry in TEMPLATE_EDGES}
    assert set(kept) == expected
    projection = [mapping[j][0] for j in range(6)]
    assert [projection[projection[j]] for j in range(6)] == [0, 0, 0, 5, 5, 5]
    return {"parameter": "P=2^(m-2)", "parameter_lower_bound": 4,
            "template_coefficients": forms, "reversal_coefficients": reversals,
            "candidate_coefficients": [[state, coefficients] for state, coefficients in candidates.items()],
            "range_checks": ranges, "raw_edges": sorted(raw_edges),
            "retained_states": sorted(states), "retained_edges": sorted(kept),
            "next_template_mapping": [mapping[j] for j in range(6)],
            "isolated_candidate_coincidences_for_P_at_least_four": isolated,
            "one_layer_projection": projection,
            "two_layer_projection": [projection[projection[j]] for j in range(6)]}
