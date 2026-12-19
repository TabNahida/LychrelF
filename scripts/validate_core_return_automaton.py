"""Independently replay folded core-return graphs and bounded integer oracles.

No generator functions are imported. Initial and ordinary transitions are
reconstructed by enumerating all eight next carry bits and solving the
column equations in a different order. Every recorded graph is then rebuilt
from its initial states. Original fixed-width core equations supply a
separate arithmetic check.
"""

import argparse
from collections import Counter, deque
from itertools import product
import json
from pathlib import Path


BITS = list(product((0, 1), repeat=8))


def initial_states(base):
    result = set()
    for x in range(base):
        for cl, cr, dl, dr, el, er, hl, hr in BITS:
            zl, zr = x + base - 1 - base*cl, x + cr - 1
            fl, fr = zl + zr + 1 - base*dl, zl + zr + dr
            yl, yr = fl + base - 1 - base*el, fl + er - 1
            if (all(0 <= d < base for d in (zl, zr, fl, fr, yl, yr))
                    and yl + yr + 1 == base*hl and yl + yr + hr == base-1):
                result.add((x, fr, cl, cr, dl, dr, el, er, hl, hr))
    return result


def independent_edges(base, state):
    wp, fp, cl, cr, dl, dr, el, er, hl, hr = state
    result = set()
    for cnl, cnr, dnl, dnr, enl, enr, hnl, hnr in BITS:
        sy = wp - hl + base*hnl
        xb = sy + hnr - base*hr
        # Eliminating z, f and y from their sums gives a linear equation 4*x=n.
        numerator = (sy - 2*(2*xb + cl + cnr - base*(cnl+cr)
                             + dl - base*dnl + fp)
                     - el - enr + base*(enl+er))
        x, remainder = divmod(numerator, 4)
        if remainder or not (0 <= x < base and 0 <= xb < base):
            continue
        zl, zr = x + xb + cl - base*cnl, x + xb + cnr - base*cr
        fl, fr = zl + zr + dl - base*dnl, zl + zr + dnr - base*dr
        yl, yr = fl + fp + el - base*enl, fl + fp + enr - base*er
        if not all(0 <= d < base for d in (zl, zr, fl, fr, yl, yr)):
            continue
        assert yl + yr + hl - base*hnl == wp
        assert yl + yr + hnr - base*hr == xb
        target = (x, fr, cnl, cnr, dnl, dnr, enl, enr, hnl, hnr)
        # At an even center, the two copies of z and f must coincide and
        # the inward carries must match their reflected original positions.
        even = (x == xb and zl == zr and fl == fr
                and (cnl, cnr) == (cr, cl) and (dnl, dnr) == (dr, dl)
                and enl == enr and hnl == hnr)
        result.add((target, x, xb, even))
    return result


def odd_center(base, state):
    wp, fp, cl, cr, dl, dr, el, er, hl, hr = state
    if cl != cr or dl != dr:
        return False
    # Solve the two remaining middle columns directly over the middle digit.
    return any(2*fp + el == y + base*er and 2*y + hl == wp + base*hr
               for y in range(base))


def reverse_width(n, base, width):
    result = 0
    for _ in range(width):
        n, digit = divmod(n, base)
        result = result*base + digit
    assert n == 0
    return result


def direct_return(w, base, width):
    image = w
    for ell in (width, width+1):
        z = image - base**ell + base*reverse_width(image, base, ell) + base-1
        if not 0 <= z < base**(ell+1):
            return False
        image = z + 1 + reverse_width(z, base, ell+1)
        if not 0 <= image < base**(ell+1):
            return False
    return image == (base-1)*base**(width+1) + base*w


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path("results/core_return_automata_bases2_36.json"))
    parser.add_argument("--output", type=Path, default=Path("results/core_return_automaton_validation.json"))
    args = parser.parse_args()
    data = json.loads(args.input.read_text(encoding="utf-8"))
    graph_checks = count_checks = core_checks = witness_checks = 0
    positive = []
    summaries = []
    for row in data["rows"]:
        b = row["base"]
        initial = initial_states(b)
        assert initial == set(map(tuple, row["initial_states"]))
        states = {tuple(item["state"]): item for item in row["states"]}
        assert len(states) == len(row["states"]) == row["reachable_state_count"]
        assert len(states) <= 256*b*b
        graph = {}
        for state, item in states.items():
            edges = independent_edges(b, state)
            recorded = {(tuple(e["target"]), e["low_w_digit"], e["high_w_digit"],
                         e["even_center_accepting"]) for e in item["edges"]}
            assert len(recorded) == len(item["edges"])
            assert edges == recorded
            assert item["odd_center_accepting"] == odd_center(b, state)
            assert all(e[0] in states for e in edges)
            graph[state] = edges
            graph_checks += 1
        reachable = set(initial)
        distances = {state: 0 for state in initial}
        queue = deque(initial)
        while queue:
            state = queue.popleft()
            for target, _, _, _ in graph[state]:
                if target not in reachable:
                    reachable.add(target)
                    distances[target] = distances[state] + 1
                    queue.append(target)
        assert reachable == set(states)
        accepting = {s for s in states if odd_center(b, s) or any(e[3] for e in graph[s])}
        useful = set(accepting)
        while True:
            new = useful | {s for s in states if any(e[0] in useful for e in graph[s])}
            if new == useful:
                break
            useful = new
        assert useful == {s for s in states if states[s]["can_reach_acceptance"]}
        assert len(useful) == row["coaccessible_state_count"]
        assert bool(accepting) == (row["status"] == "four_step_core_return_exists")
        assert row["edge_count"] == sum(len(edges) for edges in graph.values())
        assert row["odd_center_accepting_state_count"] == sum(odd_center(b, s) for s in states)
        assert row["even_center_accepting_edge_count"] == sum(e[3] for es in graph.values() for e in es)
        minimum = None
        if accepting:
            positive.append(b)
            minimum = min([2*distances[s]+1 for s in states if odd_center(b, s)]
                          + [2*distances[s]+2 for s in states if any(e[3] for e in graph[s])])
            assert minimum == row["minimum_core_width"] == row["shortest_core"]["width"]

        # Count folded paths at each width; unique arithmetic carries make
        # accepted paths unique for a fixed core, so comparison is meaningful.
        max_width = 5 if b <= 8 else 4 if b == 26 else 3
        counts, expected = Counter(initial), {}
        for depth in range(max_width//2 + 1):
            odd_width = 2*depth+1
            even_width = 2*depth+2
            expected[odd_width] = sum(n for s, n in counts.items() if odd_center(b, s))
            expected[even_width] = sum(n for s, n in counts.items() for e in graph[s] if e[3])
            following = Counter()
            for s, n in counts.items():
                for target, _, _, _ in graph[s]:
                    following[target] += n
            counts = following
        for width in range(1, max_width+1):
            direct_count = sum(direct_return(w, b, width) for w in range(b**width))
            assert direct_count == expected[width], (b, width, direct_count, expected[width])
            core_checks += b**width
            count_checks += 1

        for witness in row["representative_accepting_witnesses"]:
            width = witness["width"]
            w = int(witness["value"])
            digits = witness["digits_most_first"]
            assert len(digits) == width and all(0 <= digit < b for digit in digits)
            assert sum(digit*b**i for i, digit in enumerate(reversed(digits))) == w
            assert direct_return(w, b, width)
            state = tuple(witness["initial_state"])
            assert state in initial
            low, high = [state[0]], []
            for recorded in witness["path"]:
                edge = (tuple(recorded["target"]), recorded["low_w_digit"],
                        recorded["high_w_digit"], recorded["even_center_accepting"])
                assert edge in graph[state]
                low.append(edge[1]); high.append(edge[2]); state = edge[0]
            if witness["center"] == "even":
                assert edge[3]
                low.pop()
            else:
                assert odd_center(b, state)
            assert high + low[::-1] == witness["digits_most_first"]
            witness_checks += 1
        summaries.append({"base": b, "reachable_states": len(states),
                          "coaccessible_states": len(useful),
                          "minimum_core_width": minimum,
                          "maximum_direct_check_width": max_width})
    if data["minimum_base"] == 2 and data["maximum_base"] == 36:
        assert positive == [2, 18, 26]
    report = {"status": "independent_core_return_validation_passed", "source": str(args.input),
              "independent_initial_state_sets": len(data["rows"]),
              "transition_sets_reconstructed_by_256_carry_assignments": graph_checks,
              "complete_reachable_and_coaccessible_graphs_verified": len(data["rows"]),
              "minimum_widths_independently_verified": len(positive),
              "direct_fixed_width_core_values_checked": core_checks,
              "bounded_count_comparisons": count_checks,
              "representative_witness_paths_and_original_equations_checked": witness_checks,
              "bases_with_four_step_core_return": positive,
              "per_base_checks": summaries,
              "scope": "The all-width conclusion follows from the proved finite folded transducer; bounded enumeration independently checks its implementation.",
              "not_claimed": "No Lychrel construction is inferred without compatible outer words and nonpalindromicity."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in report.items() if k != "per_base_checks"}))


if __name__ == "__main__":
    main()
