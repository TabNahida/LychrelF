"""Independent symbolic audit of the binary six-state exterior induction."""

from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from validate_periodic_local_obstructions import components, direct_bulk

ROOT = Path(__file__).resolve().parents[1]


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


def reverse(value, width):
    return int(format(value, f"0{width}b")[::-1], 2)


def recurrent_edges(vertices, edges):
    indexes = {state: i for i, state in enumerate(vertices)}
    groups = components(len(vertices), [(indexes[s], indexes[t]) for s, t, *_ in edges])
    membership = {vertices[v]: i for i, group in enumerate(groups) for v in group}
    kept = sorted(e for e in edges if membership[e[0]] == membership[e[1]])
    return sorted({v for e in kept for v in e[:2]}), kept


def coefficients(prefix, fill, suffix):
    # Geometric sum of the unfixed middle positions, not interpolation.
    start, end = int(prefix or "0", 2), int(suffix or "0", 2)
    return (Fraction(start+fill)*Fraction(2)**(2-len(prefix)),
            Fraction(end-fill*2**len(suffix)))


def main():
    path = ROOT/"results/binary_minimum_growth_boundaries.json"
    data = json.loads(path.read_text())
    for name, digest in data["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest
    induction = data["universal_induction"]
    forms, reversals = [], []
    for phase, low, high in data["word_forms"]:
        assert phase in (0, 1) and all(len(form[0])+len(form[2]) <= 4 for form in (low, high))
        forms.append((phase, *coefficients(*low), *coefficients(*high)))
        reversals.append((*coefficients(low[2][::-1], low[1], low[0][::-1]),
                          *coefficients(high[2][::-1], high[1], high[0][::-1])))
    assert tuple(forms) == freeze(induction["template_coefficients"])
    assert tuple(reversals) == freeze(induction["reversal_coefficients"])
    assert all(c.denominator == 1 for row in forms for c in row[1:])
    forms = [tuple(map(int, row)) for row in forms]
    reversals = [tuple(map(int, row)) for row in reversals]
    complete_vertices = [(phase, x, y) for phase in (0, 1) for x in range(16) for y in range(8, 16)]
    complete_edges = []
    for phase, x, y in complete_vertices:
        for carry in (0, 1):
            low, high = x+reverse(y, 4), y+reverse(x, 4)+carry
            delta = high//16
            if delta == phase:
                complete_edges.append(((phase, x, y), (1-phase, low % 16, high//2 if delta else high), delta, carry))
    states, edges = recurrent_edges(complete_vertices, complete_edges)
    assert freeze(data["base_case"]["states"]) == tuple(states)
    assert freeze(data["base_case"]["edges"]) == tuple(edges)
    ordered = [(p, ax*4+cx, ay*4+cy) for p, ax, cx, ay, cy in forms]
    indexes = {state: i for i, state in enumerate(ordered)}
    parent_edges = {(indexes[s], indexes[t], delta, q) for s, t, delta, q in edges}
    assert parent_edges == set(freeze(data["template_edges"]))
    candidates = {(i, a, z): (p, ax+4*a, cx, 2*ay, 2*cy+z)
                  for i, (p, ax, cx, ay, cy) in enumerate(forms) for a in (0, 1) for z in (0, 1)}
    assert dict(freeze(induction["candidate_coefficients"])) == candidates
    recorded_ranges = {(freeze(r["source"]), r["incoming_carry"], r["column"]): r
                       for r in induction["range_checks"]}
    raw, checks, equality_checks = set(), 0, 0
    for source, (phase, ax, cx, ay, cy) in candidates.items():
        i, a, z = source
        rx, rcx, ry, rcy = reversals[i]
        for carry in (0, 1):
            low, high = (ax+4*z+ry, cx+rcy), (ay+2*rx, cy+2*rcx+a+carry)
            quotients = []
            for name, (slope, constant) in (("bottom", low), ("top", high)):
                row = recorded_ranges[source, carry, name]
                quotient = row["quotient"]
                assert (row["slope"], row["constant"]) == (slope, constant)
                lower_slope, upper_slope = slope-8*quotient, 8*(quotient+1)-slope
                assert lower_slope >= 0 and upper_slope >= 0
                assert 4*lower_slope+constant >= 0 and 4*upper_slope-constant > 0
                quotients.append(quotient)
                checks += 1
            low_carry, delta = quotients
            if delta != phase:
                continue
            following = (1-phase, low[0]-8*low_carry, low[1],
                         high[0]//2 if delta else high[0], high[1]//2 if delta else high[1])
            assert high[0] % 2 == 0
            projected_carry = (a+z+carry)//2
            for target, other in candidates.items():
                if (i, target[0], delta, projected_carry) not in parent_edges:
                    continue
                equality_checks += 1
                if following == other:
                    raw.add((source, target, delta, carry))
                    continue
                # If two affine pairs agree anywhere, one unequal slope
                # fixes that point. Check both coordinates at that point.
                equations = [(following[1]-other[1], following[2]-other[2]),
                             (following[3]-other[3], following[4]-other[4])]
                nonzero = next(((s, c) for s, c in equations if s), None)
                if nonzero:
                    point = Fraction(-nonzero[1], nonzero[0])
                    assert point < 4 or any(s*point+c != 0 for s, c in equations)
                else:
                    assert any(c for _, c in equations)
    assert raw == set(freeze(induction["raw_edges"]))
    kept_states, kept = recurrent_edges(sorted(candidates), sorted(raw))
    assert tuple(kept_states) == freeze(induction["retained_states"])
    assert tuple(kept) == freeze(induction["retained_edges"])
    next_mapping = []
    for phase, ax, cx, ay, cy in forms:
        expected = (phase, 2*ax, cx, 2*ay, cy)
        choices = [state for state, value in candidates.items() if value == expected]
        assert len(choices) == 1
        next_mapping.append(choices[0])
    assert tuple(next_mapping) == freeze(induction["next_template_mapping"])
    assert set(next_mapping) == set(kept_states)
    assert {(next_mapping[s], next_mapping[t], delta, carry) for s, t, delta, carry in parent_edges} == set(kept)
    projection = [state[0] for state in next_mapping]
    twice = [projection[projection[i]] for i in range(6)]
    assert projection == induction["one_layer_projection"]
    assert twice == induction["two_layer_projection"] == [0, 0, 0, 5, 5, 5]
    binary_components, _, _, _ = direct_bulk(2)
    bulk_cycle_steps = 0
    assert len(data["surviving_bulk_alternating_cycles"]) == len(binary_components) == 2
    for row in data["surviving_bulk_alternating_cycles"]:
        component = binary_components[row["component_index"]]
        assert freeze(row["representative"]) == component["states"][0]
        allowed = set(component["edges"])
        cycle = freeze(row["cycle"])
        assert cycle
        for i, edge in enumerate(cycle):
            assert edge in allowed
            assert edge[1] == cycle[(i+1) % len(cycle)][0]
            assert edge[2] != cycle[(i+1) % len(cycle)][2]
            bulk_cycle_steps += 1
    # Direct large-width checks supplement, but do not replace, the affine proof.
    literal_checks = 0
    for width in (4, 5, 6, 11, 31, 127):
        scale = 2**(width-2)
        for i, (_, low, high) in enumerate(data["word_forms"]):
            for side, form in enumerate((low, high)):
                prefix, fill, suffix = form
                word = prefix+str(fill)*(width-len(prefix)-len(suffix))+suffix
                value = int(word, 2)
                a, c = forms[i][1+2*side:3+2*side]
                ra, rc = reversals[i][2*side:2+2*side]
                assert value == a*scale+c and reverse(value, width) == ra*scale+rc
                literal_checks += 1
    result = {"status": "independent_binary_minimum_growth_induction_passed",
              "source": str(path.relative_to(ROOT)),
              "source_sha256": sha256(path.read_bytes()).hexdigest(),
              "validator_sources_sha256": {
                  str(source.relative_to(ROOT)): sha256(source.read_bytes()).hexdigest()
                  for source in (Path(__file__), ROOT/"scripts/validate_periodic_local_obstructions.py")},
              "imports_package_implementation": False,
              "base_case_complete_vertices": len(complete_vertices),
              "base_case_complete_edges": len(complete_edges),
              "symbolic_candidate_vertices": len(candidates), "affine_range_checks": checks,
              "affine_candidate_equality_checks": equality_checks, "symbolic_raw_edges": len(raw),
              "retained_vertices": len(kept_states), "retained_edges": len(kept),
              "two_layer_projection": twice, "supplemental_literal_word_checks": literal_checks,
              "independently_regenerated_binary_bulk_components": len(binary_components),
              "alternating_bulk_cycle_steps": bulk_cycle_steps,
              "scope": "An algebraic induction for all exterior widths m>=4, not an extrapolation from finite profiles."}
    (ROOT/"results/binary_minimum_growth_boundaries_validation.json").write_text(
        json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
