"""Independent boundary and center audit supplementing the quotient review.

Derive all initial states directly over b=154+128*k, k>=0. Recompute the
displayed center equations and their roots without either symbolic
transition engine. Replay the frozen complete graph checker read-only.
"""

from collections import Counter, deque
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import ceil, floor, lcm
from pathlib import Path

from validate_quotient_outer_family import audit_graph, audit_outer

ROOT = Path(__file__).resolve().parents[1]


def affine(raw):
    return F(raw[0], raw[2]), F(raw[1], raw[2])


def add(*terms):
    return tuple(sum(term[i] for term in terms) for i in (0, 1))


def encode(expression):
    a, c = expression
    denominator = lcm(a.denominator, c.denominator)
    return [int(a*denominator), int(c*denominator), denominator]


def initial_states_all_bases(rows):
    """Solve outer columns for x, then all digit bounds in integer k>=0."""
    legal = []
    for cl, cr, dl, dr, el, er in product((0, 1), repeat=6):
        x = F(el-2+2*cl+2*dl, 4), F(3-er-2*cr, 4)
        zl = add(x, (F(1-cl), F(-1)))
        zr = add(x, (F(0), F(cr-1)))
        fl = add(zl, zr, (F(-dl), F(1)))
        fr = add(zl, zr, (F(0), F(dr)))
        yl = add(fl, (F(1-el), F(-1)))
        yr = add(fl, (F(0), F(er-1)))
        assert add(yl, yr) == (F(1), F(-1))
        lower, upper = 0, None
        for a, c in (x, zl, zr, fl, fr, yl, yr):
            slope, initial = 128*a, 154*a+c
            assert slope.denominator == 1
            if initial.denominator != 1:
                lower, upper = 1, 0
                break
            for m, d in ((slope, initial), (128-slope, 153-initial)):
                if m > 0:
                    lower = max(lower, ceil(-d/m))
                elif m < 0:
                    upper = floor(-d/m) if upper is None else min(upper, floor(-d/m))
                elif d < 0:
                    lower, upper = 1, 0
                    break
            if upper is not None and lower > upper:
                break
        if upper is None or lower <= upper:
            assert lower == 0 and upper is None
            legal.append((x, fr, (cl, cr, dl, dr, el, er, 1, 0)))
    expected = [(affine(row["state"][0]), affine(row["state"][1]), tuple(row["state"][2]))
                for row in rows[:4]]
    assert set(legal) == set(expected) and len(legal) == 4
    return {"outer_carry_assignments": 64, "legal_boundary_classes": 4,
            "exact_parameter_domain": "Every integer k>=0, b=154+128*k",
            "method": "Derive x from the outer g equation; intersect exact affine digit inequalities and integrality over the full k half-line."}


def centers(rows):
    odd, even = [], []
    for row in rows:
        p, t = affine(row["state"][0]), affine(row["state"][1])
        cl, cr, dl, dr, el, er, hl, hr = row["state"][2]
        if cl == cr and dl == dr:
            expression = 4*t[0]-p[0]-2*er-hr, 4*t[1]-p[1]+2*el+hl
            assert expression[0] != 0 and -expression[1]/expression[0] < 154
            odd.append(encode(expression))
        for edge in row["edges"]:
            target = rows[edge["target"]]
            cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = target["state"][2]
            if ((cnl, cnr) == (cr, cl) and (dnl, dnr) == (dr, dl)
                    and enl == enr and hnl == hnr):
                low, high = affine(target["state"][0]), affine(edge["high_digit"])
                expression = tuple(a-b for a, b in zip(low, high))
                assert expression[0] != 0 and -expression[1]/expression[0] < 154
                even.append(encode(expression))
    assert odd == [[3, 2, 8], [-5, 10, 8], [-1, 26, 16], [-17, 42, 16],
                   [-85, -30, 32], [-117, 2, 32], [51, -46, 32], [19, -14, 32],
                   [-181, -414, 128], [-309, -286, 128], [-273, 58, 256], [-529, 314, 256]]
    assert even == [[-3, -2, 16], [1, -26, 32], [181, 414, 256]]
    return {"odd_center_affines": odd, "even_center_affines": even,
            "all_roots_strictly_below_154": True,
            "scope": "No center root throughout the entire b>=154 half-line, even before extra digit constraints."}


def graph_shape(data):
    rows = data["states"]
    depth = {i: 0 for i in data["initial_states"]}
    queue = deque(depth)
    while queue:
        source = queue.popleft()
        for edge in rows[source]["edges"]:
            target = edge["target"]
            if target not in depth:
                depth[target] = depth[source]+1
                queue.append(target)
    assert len(depth) == 48
    shape = [{"depth": k, "states": sum(value == k for value in depth.values()),
              "edges": sum(len(rows[i]["edges"]) for i, value in depth.items() if value == k)}
             for k in range(4)]
    assert shape == [{"depth": 0, "states": 4, "edges": 16},
                     {"depth": 1, "states": 12, "edges": 16},
                     {"depth": 2, "states": 16, "edges": 16},
                     {"depth": 3, "states": 16, "edges": 0}]
    domains = Counter(tuple(row["domain"].values()) for row in rows)
    assert domains == {(26, 128, 154, None): 40, (26, 256, 282, None): 4,
                       (154, 256, 154, None): 4}
    return {"shortest_depth_layers": shape,
            "domain_partition_counts": [40, 4, 4], "dead_states": sum(not row["edges"] for row in rows)}


def main():
    graph = json.loads((ROOT/"results/quotient_core_obstruction.json").read_text())
    outer = json.loads((ROOT/"results/quotient_outer_family.json").read_text())
    for data in (graph, outer):
        for name, expected in data["sources_sha256"].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected
    assert 3*pow(2, 8, 13) % 13 == pow(2, 12, 13) == 1
    assert 4095*46 == 13*14490 and 14490 % 128 == 26
    assert 14 < 9*2**4
    names = ["docs/quotient-outer-family.md", "lychrelf/quotient_outer_bases.py",
             "scripts/probe_quotient_outer_family.py", "scripts/probe_quotient_core_domains.py",
             "scripts/certify_quotient_core_obstruction.py", "scripts/validate_quotient_outer_family.py",
             "scripts/validate_base2906_carry_structure.py", "tests/test_quotient_outer_family.py",
             "results/quotient_outer_family.json", "results/quotient_core_domain_exploration.json",
             "results/quotient_core_obstruction.json", "results/quotient_outer_family_validation.json",
             "docs/outer-base-arithmetic.md", "docs/core-return-automaton.md",
             "docs/quotient-outer-family-review.md", "scripts/review_quotient_outer_family.py"]
    report = {"status": "quotient_outer_family_conceptual_and_symbolic_review_passed",
              "conceptual_defects_found": [], "author_files_modified": False,
              "initialization_all_base_audit": initial_states_all_bases(graph["states"]),
              "independent_center_root_audit": centers(graph["states"]),
              "graph_shape_audit": graph_shape(graph),
              "read_only_complete_graph_checker_replay": audit_graph(graph),
              "outer_sample_checker_replay": audit_outer(outer),
              "all_index_outer_proof": "Reviewed the modular identities, monotone early-exponent bound, seven late-exponent remainders, and the forbidden-minus-one condition. It does not assume a prime modulus or extrapolate samples.",
              "sources_and_artifacts_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names},
              "scope": "The full progression and every core width are covered for the specified four-half-step core equation. Other return equations and Lychrel existence in these bases are not classified."}
    (ROOT/"results/quotient_outer_family_review.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({key: value for key, value in report.items()
                      if key not in ("sources_and_artifacts_sha256", "independent_center_root_audit")}, indent=2))


if __name__ == "__main__":
    main()
