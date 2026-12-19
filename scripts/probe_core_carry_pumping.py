"""Test controlled carry-cycle insertion without extending the width BFS.

The finite catalogue comes from the saved width-eleven symbolic witnesses.
An actual state loop is rigid in its base. A carry-only loop is instead
followed symbolically until a finite-domain proof, a failure, or a stated
repetition budget. No resource-limited case is promoted to an exclusion.
"""

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path

from parametric_core_bases import BASE, Domain, check_word, odd_domain, starts


def contains(domain, base):
    return (domain is not None and domain.lower <= base
            and (domain.upper is None or base <= domain.upper)
            and base % domain.modulus == domain.residue)


def numeric_state(state, base):
    return (state[0].value(base), state[1].value(base), *state[2:])


def state_record(state):
    return {"low_digit": state[0].record(), "high_image_digit": state[1].record(),
            "carries": list(state[2:])}


def fixed_edge(state, domain, bits):
    p, t, cl, cr, dl, dr, el, er, hl, hr = state
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = bits
    sy = p - hl + BASE * hnl
    high = sy + hnr - BASE * hr
    low = (sy - 2 * (2 * high + cl + cnr - BASE * (cnl + cr)
                     + dl - BASE * dnl + t) - el - enr + BASE * (enl + er)) / 4
    zl = low + high + cl - BASE * cnl
    zr = low + high + cnr - BASE * cr
    fl = zl + zr + dl - BASE * dnl
    fr = zl + zr + dnr - BASE * dr
    yl = fl + t + el - BASE * enl
    yr = fl + t + enr - BASE * er
    restrictions = [("high_core_digit", "digit", high), ("low_core_digit", "integral", low),
                    ("low_core_digit", "digit", low)]
    restrictions += [(name, "digit", value) for name, value in
                     (("z_low", zl), ("z_high", zr), ("f_low", fl), ("f_high", fr),
                      ("y_low", yl), ("y_high", yr))]
    for name, restriction, expression in restrictions:
        before = domain
        domain = getattr(domain, restriction)(expression)
        if domain is None:
            return None, {"source": state_record(state), "next_carries": list(bits),
                          "failed_expression": name, "restriction": restriction,
                          "affine_expression": expression.record(),
                          "domain_before_failed_restriction": before.record()}
    even = None
    if ((cnl, cnr) == (cr, cl) and (dnl, dnr) == (dr, dl)
            and enl == enr and hnl == hnr):
        even = domain.zero(low - high)
    return ((low, fr, *bits), domain, low, high, even), None


def follow(state, domain, low, high, word):
    last_even = None
    trace = []
    for bits in word:
        edge, failure = fixed_edge(state, domain, bits)
        if edge is None:
            return None, {"completed_edges": trace, "failed_edge": failure}
        state, domain, x, xb, last_even = edge
        low, high = low + [x], high + [xb]
        trace.append({"state": state_record(state), "base_domain": domain.record()})
    return (state, domain, low, high, last_even), trace


def simple_cycles(graph):
    cycles = []
    for first in sorted(graph):
        def visit(path):
            for target in sorted(graph[path[-1]]):
                if target == first:
                    cycles.append(tuple(path))
                elif target > first and target not in path:
                    visit(path + [target])
        visit([first])
    return cycles


def bitword(word):
    return ["".join(map(str, bits)) for bits in word]


def self_loop_certificate(state, domain, loop, suffix, parity):
    """Recognize the three analytically solved suffixes of the remaining loop."""
    fixed = tuple(map(int, "00001100"))
    if loop != (fixed,) or state[2:] != fixed:
        return None
    if state[0] != (BASE - 2) / 16 or state[1] != (5 * BASE - 2) / 8:
        return None
    cases = {
        (("00001100",), "even"): (9, [-7, -2, 2, 4]),
        (("00011100", "00111101"), "odd"): (2, [-61, 34, -34, 16]),
        (("00011100", "00111101", "00101110", "00011100"), "even"):
            (2, [-223, 502, -502, 256]),
    }
    key = (tuple(bitword(suffix)), parity)
    if key not in cases:
        return None
    bound, center = cases[key]
    assert domain.modulus % 16 == 0 and domain.residue % 16 == 2
    assert contains(domain, 2)
    # The invariant and the three norm bounds are proved in the linked note.
    # The finite admissible interval contains only base two.
    assert [b for b in range(2, bound + 1) if contains(domain, b)] == [2]
    assert numeric_state(state, 2)[:2] == (0, 1)
    first, _ = fixed_edge(state, domain, fixed)
    assert first is not None and contains(first[1], 2)
    assert numeric_state(first[0], 2)[:2] == (0, 0)
    second, _ = fixed_edge(first[0], first[1], fixed)
    assert second is None or not contains(second[1], 2)
    for first_suffix in {suffix[0], fixed}:
        edge, _ = fixed_edge(first[0], first[1], first_suffix)
        assert edge is None or not contains(edge[1], 2)
    return {"status": "self_loop_norm_proves_only_zero_repetitions",
            "only_accepting_base": 2, "only_accepting_repetition": 0,
            "necessary_maximum_base_from_norm": bound,
            "center_linear_form_p_t_bminus1_over_denominator": center,
            "invariant_Q": "4u^2 - 2uv + 4v^2, with u=p-2(b-1)/15 and v=t-8(b-1)/15",
            "initial_invariant": "(8(b-1)^2 + 45(b-1) + 75)/120"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-repetitions", type=int, default=32)
    parser.add_argument("--skip-analytic", action="store_true",
                        help="Reproduce the initial bounded probe before the self-loop proof.")
    parser.add_argument("--output", type=Path, default=Path("results/core_carry_pumping.json"))
    args = parser.parse_args()
    source = Path("results/parametric_core_bases_width11.json")
    data = json.loads(source.read_text())
    graph = defaultdict(set)
    for row in data["accepting_paths"]:
        path = [tuple(state["carries"]) for state in row["symbolic_state_path"]]
        for old, new in zip(path, path[1:]):
            graph[old].add(new)
            graph[new]
    cycles = simple_cycles(graph)
    templates = {}
    for row in data["accepting_paths"]:
        path = [tuple(state["carries"]) for state in row["symbolic_state_path"]]
        # An even accepting edge must remain in the fixed suffix, because
        # its center test depends on both endpoint states of that edge.
        insertion_count = len(path) if row["center_parity"] == "odd" else len(path) - 1
        for index in range(insertion_count):
            for cycle in cycles:
                if path[index] not in cycle:
                    continue
                offset = cycle.index(path[index])
                rotated = cycle[offset:] + cycle[:offset]
                loop = rotated[1:] + rotated[:1]
                key = (tuple(path[:index + 1]), loop, tuple(path[index + 1:]), row["center_parity"])
                base = row["base_domain"]["minimum_base"]
                if key in templates:
                    assert templates[key] == base
                templates[key] = base

    records = []
    for (prefix, loop, suffix, parity), original_base in sorted(templates.items()):
        state = next(s for s in starts() if s[2:] == prefix[0])
        begin, trace = follow(state, Domain(), [state[0]], [], prefix[1:])
        assert begin is not None
        state, domain, low, high, _ = begin
        record = {"original_base": original_base, "prefix_carries": bitword(prefix),
                  "repeated_carries": bitword(loop), "suffix_carries": bitword(suffix),
                  "center_parity": parity, "prefix_trace": trace,
                  "prefix_base_domain": domain.record()}
        analytic = self_loop_certificate(state, domain, loop, suffix, parity)
        if analytic is not None and not args.skip_analytic:
            record.update(analytic)
            records.append(record)
            continue
        if domain.upper is not None:
            record.update(status="finite_base_domain_before_repetition", finite_domain=domain.record())
            records.append(record)
            continue
        once, once_trace = follow(state, domain, low, high, loop)
        if once is not None and contains(once[1], original_base):
            if numeric_state(once[0], original_base) == numeric_state(state, original_base):
                record.update(status="actual_state_loop_fixes_original_base",
                              repeated_loop_trace=once_trace,
                              closing_state=list(numeric_state(state, original_base)),
                              only_accepting_base=original_base)
                records.append(record)
                continue

        accepted = []
        for repetition in range(args.max_repetitions + 1):
            ending, ending_trace = follow(state, domain, low, high, suffix)
            if ending is not None:
                final, final_domain, final_low, final_high, even = ending
                accepted_domain = odd_domain(final, final_domain) if parity == "odd" else even
                if accepted_domain is not None:
                    assert accepted_domain.lower == accepted_domain.upper
                    base = accepted_domain.lower
                    digits = final_high + list(reversed(final_low if parity == "odd" else final_low[:-1]))
                    witness = check_word(base, [digit.value(base) for digit in digits])
                    accepted.append({"repetitions": repetition, "witness": witness})
            if repetition == args.max_repetitions:
                record.update(status="repetition_budget_reached", repetitions_checked=args.max_repetitions,
                              last_base_domain=domain.record(), accepted=accepted)
                break
            progressed, progress_trace = follow(state, domain, low, high, loop)
            if progressed is None:
                record.update(status="all_later_repetitions_infeasible",
                              first_infeasible_repetition=repetition + 1,
                              failure_certificate=progress_trace, accepted=accepted)
                break
            state, domain, low, high, _ = progressed
            if domain.upper is not None:
                record.update(status="all_later_bases_in_one_finite_domain",
                              first_bounded_repetition=repetition + 1,
                              finite_domain=domain.record(), last_loop_trace=progress_trace, accepted=accepted)
                break
        records.append(record)

    counts = Counter(row["status"] for row in records)
    report = {
        "status": "controlled_carry_pumping_catalogue_checked",
        "proof_document": "docs/core-base-carry-pumping.md",
        "source": str(source), "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "carry_graph_vertices": len(graph), "carry_graph_edges": sum(map(len, graph.values())),
        "simple_cycles": [bitword(cycle) for cycle in cycles],
        "template_count": len(records), "maximum_repetitions": args.max_repetitions,
        "self_loop_analytic_proof_applied": not args.skip_analytic,
        "status_counts": dict(counts), "templates": records,
        "scope": "Only cycle insertions in the carry-bit graph of the saved width-eleven witnesses.",
        "infinite_accepting_base_family_proved": False, "novelty_claimed": False,
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: value for key, value in report.items() if key != "templates"}))


if __name__ == "__main__":
    main()
