"""Audit symbolic base domains against concrete digits and carry graphs."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

from core_return_automaton import initial_states, odd_center, transitions as concrete_edges
from parametric_core_bases import Affine, Domain, odd_domain, starts, transitions


def contains(domain, base):
    return (domain is not None and domain.lower <= base
            and (domain.upper is None or base <= domain.upper)
            and base % domain.modulus == domain.residue)


def evaluate(state, base):
    return (state[0].value(base), state[1].value(base), *state[2:])


def domain_audit():
    checks = 0
    for modulus in (1, 2, 4, 8):
        for residue in range(modulus):
            for upper in (31, None):
                domain = Domain(residue, modulus, 2, upper).bounded()
                for a in range(-5, 6):
                    for c in range(-9, 10):
                        for den in (1, 2, 4, 8, 16):
                            expression = Affine(a, c, den)
                            variants = [domain.integral(expression), domain.nonnegative(expression),
                                        domain.digit(expression), domain.zero(expression)]
                            for base in range(2, 66):
                                value = Fraction(a * base + c, den)
                                expected = [value.denominator == 1, value >= 0,
                                            0 <= value <= base - 1, value == 0]
                                for transformed, valid in zip(variants, expected):
                                    assert contains(transformed, base) == (contains(domain, base) and valid)
                                    checks += 1
    return checks


def graph_audit(max_width, bases):
    frontier = {(state, Domain()) for state in starts()}
    concrete = {base: set(initial_states(base)) for base in bases}
    state_checks = edge_checks = odd_checks = layer_checks = 0
    minimum = {}
    for depth in range((max_width + 1) // 2):
        width = 2 * depth + 1
        symbolic_at = {base: set() for base in bases}
        symbolic_edges = {base: {} for base in bases}
        symbolic_odd = {base: set() for base in bases}
        next_frontier = set()
        for state, domain in frontier:
            legal_bases = [base for base in bases if contains(domain, base)]
            accepting = odd_domain(state, domain)
            for base in legal_bases:
                source = evaluate(state, base)
                symbolic_at[base].add(source)
                symbolic_edges[base].setdefault(source, set())
                if contains(accepting, base):
                    symbolic_odd[base].add(source)
            if width + 1 > max_width:
                continue
            for target, target_domain, low, high, even in transitions(state, domain):
                next_frontier.add((target, target_domain))
                for base in legal_bases:
                    if contains(target_domain, base):
                        source = evaluate(state, base)
                        symbolic_edges[base][source].add((evaluate(target, base), low.value(base),
                                                         high.value(base), contains(even, base)))
        next_concrete = {}
        for base in bases:
            assert symbolic_at[base] == concrete[base], (base, depth, "state projection")
            state_checks += len(concrete[base])
            expected_odd = {s for s in concrete[base] if odd_center(base, s)}
            assert expected_odd == symbolic_odd[base], (base, depth, "odd centers")
            odd_checks += len(concrete[base])
            if expected_odd:
                minimum.setdefault(base, width)
            targets = set()
            if width + 1 <= max_width:
                for source in concrete[base]:
                    edges = {(tuple(edge["target"]), edge["low_w_digit"], edge["high_w_digit"],
                              edge["even_center_accepting"])
                             for edge in concrete_edges(base, source)}
                    assert edges == symbolic_edges[base][source], (base, depth, source)
                    edge_checks += 1
                    targets.update(edge[0] for edge in edges)
                    if any(edge[3] for edge in edges):
                        minimum.setdefault(base, width + 1)
            next_concrete[base] = targets
            layer_checks += 1
        frontier, concrete = next_frontier, next_concrete
        print(json.dumps({"depth": depth, "projected_state_checks": state_checks,
                          "complete_edge_set_checks": edge_checks}), flush=True)
    return {"bases": bases, "maximum_core_width": max_width,
            "base_layer_set_comparisons": layer_checks, "projected_state_checks": state_checks,
            "complete_edge_set_checks": edge_checks, "odd_center_checks": odd_checks,
            "minimum_core_widths_in_projection": dict(sorted(minimum.items()))}


def path_audit(path):
    data = json.loads(path.read_text())
    checks = 0
    for record in data["accepting_paths"]:
        domain = record["base_domain"]
        assert domain["minimum_base"] == domain["maximum_base"]
        base = domain["minimum_base"]
        states = [(Affine(*s["low_digit"]).value(base), Affine(*s["high_image_digit"]).value(base),
                   *s["carries"]) for s in record["symbolic_state_path"]]
        assert states[0] in set(initial_states(base))
        word = record["integer_witness"]["digits_most_first"]
        for i, (source, target) in enumerate(zip(states, states[1:])):
            low = word[-i-2]
            high = word[i]
            candidates = [e for e in concrete_edges(base, source)
                          if tuple(e["target"]) == target and e["low_w_digit"] == low
                          and e["high_w_digit"] == high]
            assert len(candidates) == 1
            if record["center_parity"] == "even" and i == len(states) - 2:
                assert candidates[0]["even_center_accepting"]
            checks += 1
        if record["center_parity"] == "odd":
            assert odd_center(base, states[-1])
    return {"accepting_paths_checked": len(data["accepting_paths"]), "path_edges_checked": checks}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-width", type=int, default=11)
    parser.add_argument("--input", type=Path, default=Path("results/parametric_core_bases_width11.json"))
    parser.add_argument("--output", type=Path, default=Path("results/parametric_core_base_validation.json"))
    args = parser.parse_args()
    domains = domain_audit()
    # The symbolic enumerator has no base cutoff. This separate finite audit
    # uses the older digit-loop generator, which does not divide affine forms.
    bases = [base for base in range(2, 151) if base % 4 == 2] + [194, 386, 482, 1286]
    report = {"status": "independent_symbolic_domain_and_numeric_graph_audits_passed",
              "domain_membership_checks": domains,
              "graph_projection": graph_audit(args.max_width, bases),
              "recorded_paths": path_audit(args.input)}
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
