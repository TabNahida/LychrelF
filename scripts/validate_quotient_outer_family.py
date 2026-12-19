"""Independent quotient-family arithmetic and complete symbolic graph audit.

The graph audit enumerates all 256 carry assignments using a frozen
Fraction-based column solver and independent domain intersections. It
imports neither symbolic producer nor either symbolic transition engine.
"""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

from validate_base2906_carry_structure import add, affine, edge, integer_return, record, restrict, saved_domain, scale

ROOT = Path(__file__).resolve().parents[1]
sys.set_int_max_str_digits(0)


def reverse(value, base, width):
    answer = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        answer = answer * base + digit
    assert value == 0
    return answer


def audit_outer(data):
    base, equation_checks, exponents = 26, 0, 0
    for j, row in enumerate(data["outer_samples"]):
        a, modulus = 8 + 12 * j, 2 * base + 7
        assert row["index"] == j and row["base"] == base
        assert row["minimum_outer_width"] == a and row["modulus"] == modulus
        assert 13 * modulus == 3 * 2 ** a - 1 and base % 12 == 2
        # Independent recurrence over every earlier exponent in this sample.
        residue = 1
        for s in range(a + 1):
            assert residue != modulus - 1
            assert (3 * residue % modulus == 1) == (s == a)
            residue = -2 * residue % modulus; exponents += 1
        assert row["early_absolute_bound"] == 3 * 2 ** (a - 4) + 1 < modulus
        assert row["early_exponent_maximum"] == a - 4
        assert row["late_target_nonzero_remainders"] == [-3, 3, -9]
        assert row["late_forbidden_nonzero_remainders"] == [4, -5, 13, -23]
        outer = row["scalar_construction"]
        assert outer["outer_shell_exists"] and outer["minimum_prefix_width"] == a
        path = outer["scalar_path"]
        assert len(path) == a - 2 and len(set(path)) == len(path)
        assert path[0] == base // 2 - 1 and path[-1] == 2 * base - 2
        for x, y in zip(path, path[1:]):
            assert 0 < x <= 2 * base
            assert 2 * y == 2 * base - 2 - x + modulus * (x % 2)
        digits = outer["shortest_U_digits"]
        assert len(digits) == a and digits[0] == 1 and all(0 <= d < base for d in digits)
        u = 0
        for digit in digits: u = u * base + digit
        large, small = base ** a, base ** (a - 1)
        p = large + small - 1 - u
        raw, rem = divmod(p - u - 1, base)
        assert rem == 0 and 0 <= raw < small
        v = reverse(raw, base, a - 1); t = v + reverse(u, base, a)
        assert row["outer_values"] == dict(zip(("u", "v", "p", "t"), map(str, (u, v, p, t))))
        assert small <= u < large and small <= p < large and 0 <= v < small and 0 <= t < large
        assert p == u + 1 + base * reverse(v, base, a - 1)
        assert t == v + reverse(u, base, a)
        assert p + reverse(t, base, a) + 1 == base * (u + 1)
        assert reverse(p, base, a) + reverse(u, base, a) == large
        equation_checks += 4
        base = 4096 * base + 14490
    return {"outer_samples": len(data["outer_samples"]), "earlier_exponent_checks": exponents,
            "original_outer_equations": equation_checks}


def audit_graph(data):
    assert data["status"] == "complete_all_width_symbolic_rejection"
    assert saved_domain(data["base_domain"]) == (26, 128, 154, None)
    rows = data["states"]

    def key(row):
        p, t, bits = row["state"]
        return affine(p), affine(t), tuple(bits), saved_domain(row["domain"])

    nodes = [key(row) for row in rows]
    assert len(set(nodes)) == len(nodes) == data["state_count"] == 48
    ids = {node: i for i, node in enumerate(nodes)}
    expected_initial = [
        ((F(0), F(0)), (F(1), F(-1)), (0, 1, 1, 0, 0, 1, 1, 0)),
        ((F(1, 2), F(0)), (F(1), F(-1)), (1, 1, 1, 0, 0, 1, 1, 0)),
        ((F(1, 4), F(1, 2)), (F(1, 2), F(-1)), (1, 0, 0, 0, 1, 1, 1, 0)),
        ((F(1, 4), F(1, 2)), (F(1, 2), F(0)), (1, 0, 0, 1, 1, 1, 1, 0))]
    assert data["initial_states"] == [0, 1, 2, 3]
    assert nodes[:4] == [(*state, (26, 128, 154, None)) for state in expected_initial]
    examined, legal = 0, 0
    for i, (p, t, old, domain) in enumerate(nodes):
        row = rows[i]; assert row["id"] == i and row["odd_acceptance"] is None
        cl, cr, dl, dr, el, er, hl, hr = old
        if cl == cr and dl == dr:
            middle = add(scale(2, t), (F(-er), F(el)))
            equality = add(scale(2, middle), scale(-1, p), (F(-hr), F(hl)))
            assert restrict(domain, [middle], equality) is None
        expected = []
        for new in product((0, 1), repeat=8):
            digits = edge(p, t, old, new); examined += 1
            target_domain = restrict(domain, list(digits.values()))
            if target_domain is None: continue
            target = (digits["low_core_digit"], digits["f_high"], new, target_domain)
            assert target in ids
            cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
            if (cnl, cnr) == (cr, cl) and (dnl, dnr) == (dr, dl) and enl == enr and hnl == hnr:
                equality = add(digits["low_core_digit"], scale(-1, digits["high_core_digit"]))
                assert restrict(target_domain, [], equality) is None
            expected.append((ids[target], tuple(record(digits["high_core_digit"]))))
            legal += 1
        actual = [(e["target"], tuple(e["high_digit"])) for e in row["edges"]]
        assert sorted(actual) == sorted(expected)
    reached, pending = set(data["initial_states"]), list(data["initial_states"])
    while pending:
        for e in rows[pending.pop()]["edges"]:
            if e["target"] not in reached: reached.add(e["target"]); pending.append(e["target"])
    assert len(reached) == len(rows)
    # Independently check the displayed padding loop and finite depth table.
    depths = {i: 0 for i in data["initial_states"]}
    frontier = list(depths)
    for depth in range(1, 5):
        following = []
        for source in frontier:
            for item in rows[source]["edges"]:
                target = item["target"]
                if target not in depths:
                    depths[target] = depth; following.append(target)
        frontier = following
    assert len(depths) == 48
    assert [sum(d == layer for d in depths.values()) for layer in range(4)] == [4, 12, 16, 16]
    for source, row in enumerate(rows):
        for item in row["edges"]:
            if source == 0:
                assert item["target"] in data["initial_states"]
            else:
                assert depths[item["target"]] > depths[source]
    assert sum(not row["edges"] for row in rows) == 37
    assert data["edge_count"] == legal == 48
    assert data["odd_acceptances"] == data["even_acceptances"] == 0
    assert data["cap_reached"] is False
    return {"symbolic_states": len(rows), "all_carry_assignments_checked": examined,
            "complete_symbolic_edges": legal, "odd_and_even_acceptances": 0}


def main():
    names = ["results/quotient_outer_family.json", "results/quotient_core_obstruction.json"]
    outer, graph = [json.loads((ROOT/name).read_text()) for name in names]
    for data in (outer, graph):
        for name, expected in data["sources_sha256"].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected
    controls = audit_outer(outer)
    proof = audit_graph(graph)
    integer_return(26, [6, 14, 7])
    sources = names + ["scripts/validate_quotient_outer_family.py",
                       "scripts/validate_base2906_carry_structure.py",
                       "docs/quotient-outer-family.md"]
    report = {"status": "quotient_outer_family_and_all_width_core_exclusion_verified",
              "outer_controls": controls, "complete_core_graph": proof,
              "base26_positive_control": [6, 14, 7],
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
              "scope": "General outer-family theorem uses the documented size and divisibility proof. The complete symbolic graph excludes every width for b=26 modulo128, b>=154; base26 remains positive. Finite sample probes are not extrapolated."}
    (ROOT/"results/quotient_outer_family_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items() if k != "sources_sha256"}))


if __name__ == "__main__":
    main()
