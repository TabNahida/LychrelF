"""Independently reconstruct every carry choice in the dyadic core sieve.

Only the frozen independent Fraction column solver is reused. Neither
symbolic producer, transition engine, nor singleton canonicalizer is imported.
"""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from validate_base2906_carry_structure import (
    add, affine, edge, integer_return, record, restrict, saved_domain, scale,
)

ROOT = Path(__file__).resolve().parents[1]


def decode(row):
    p, t, bits = row["state"]
    return affine(p), affine(t), tuple(bits), saved_domain(row["domain"])


def acceptance(value):
    return saved_domain(value) if value else None


def audit_graph(graph):
    assert graph["status"] == "complete_domain_graph" and graph["cap"] is None
    assert graph["pending_sources"] == []
    rows = graph["states"]
    nodes = list(map(decode, rows)); ids = {node: i for i, node in enumerate(nodes)}
    assert len(nodes) == len(ids) == graph["state_count"] == graph["expanded_sources"]
    domain = saved_domain(graph["base_domain"])
    residue, modulus, lower, upper = domain
    assert lower == residue >= 2 and residue % 4 == 2 and upper is None
    assert modulus >= 4 and modulus & (modulus-1) == 0 and residue < modulus
    initial = [
        ((F(0), F(0)), (F(1), F(-1)), (0, 1, 1, 0, 0, 1, 1, 0)),
        ((F(1, 2), F(0)), (F(1), F(-1)), (1, 1, 1, 0, 0, 1, 1, 0)),
        ((F(1, 4), F(1, 2)), (F(1, 2), F(-1)), (1, 0, 0, 0, 1, 1, 1, 0)),
        ((F(1, 4), F(1, 2)), (F(1, 2), F(0)), (1, 0, 0, 1, 1, 1, 1, 0))]
    assert graph["initial_states"] == [0, 1, 2, 3]
    assert nodes[:4] == [(*state, domain) for state in initial]
    accepted, odd_count, even_count, edges, singleton_edges = set(), 0, 0, 0, 0
    for i, (p, t, old, dom) in enumerate(nodes):
        assert rows[i]["id"] == i
        if dom[2] == dom[3]:
            assert p[0] == t[0] == 0
        cl, cr, dl, dr, el, er, hl, hr = old
        odd = None
        if cl == cr and dl == dr:
            middle = add(scale(2, t), (F(-er), F(el)))
            equality = add(scale(2, middle), scale(-1, p), (F(-hr), F(hl)))
            odd = restrict(dom, [middle], equality)
        assert odd == acceptance(rows[i]["odd_acceptance"])
        if odd:
            assert odd[2] == odd[3]
            accepted.add(odd[2]); odd_count += 1
        expected = []
        for new in product((0, 1), repeat=8):
            digits = edge(p, t, old, new)
            td = restrict(dom, list(digits.values()))
            if td is None:
                continue
            low, following = digits["low_core_digit"], digits["f_high"]
            if td[2] == td[3]:
                base = td[2]
                low = F(0), low[0]*base+low[1]
                following = F(0), following[0]*base+following[1]
                assert low[1].denominator == following[1].denominator == 1
                singleton_edges += 1
            target = low, following, new, td
            assert target in ids
            cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
            even = None
            if ((cnl, cnr) == (cr, cl) and (dnl, dnr) == (dr, dl)
                    and enl == enr and hnl == hnr):
                even = restrict(td, [], add(digits["low_core_digit"], scale(-1, digits["high_core_digit"])))
            if even:
                assert even[2] == even[3]
                accepted.add(even[2]); even_count += 1
            expected.append((ids[target], tuple(record(digits["high_core_digit"])), even))
        actual = [(e["target"], tuple(e["high_digit"]), acceptance(e["even_acceptance"]))
                  for e in rows[i]["edges"]]
        assert sorted(actual, key=repr) == sorted(expected, key=repr)
        edges += len(expected)
    reached = set(graph["initial_states"]); pending = list(reached)
    while pending:
        for item in rows[pending.pop()]["edges"]:
            if item["target"] not in reached:
                reached.add(item["target"]); pending.append(item["target"])
    assert len(reached) == len(nodes)
    assert edges == graph["edge_count"]
    assert sorted(accepted) == graph["accepted_bases"]
    return {"base_residue": residue, "base_modulus": modulus, "states": len(nodes),
            "all_carry_choices": 256*len(nodes), "edges": edges,
            "singleton_states": sum(n[3][2] == n[3][3] for n in nodes),
            "edges_with_singleton_targets": singleton_edges,
            "odd_acceptances": odd_count, "even_acceptances": even_count,
            "accepted_bases": sorted(accepted)}


def verify_payload(data):
    profiles = [(10, 32), (14, 32), (22, 64), (38, 64), (26, 128),
                (30, 256), (70, 256), (194, 256), (218, 256)]
    assert data["profiles"] == [list(p) for p in profiles]
    assert len(data["graphs"]) == len(profiles)
    results = [audit_graph(g) for g in data["graphs"]]
    assert [(r["base_residue"], r["base_modulus"]) for r in results] == profiles
    assert [r["accepted_bases"] for r in results] == [[], [], [], [], [26], [], [], [], []]
    excluded = [r for r in range(2, 256, 4) if any(r % m == a for a, m in profiles)]
    assert all(sum(r % m == a for a, m in profiles) <= 1 for r in range(256))
    assert excluded == data["excluded_residues_mod256_except_base26"] and len(excluded) == 30
    remaining = [r for r in range(2, 256, 4) if r not in excluded]
    assert remaining == data["remaining_residues_mod256"] and len(remaining) == 34
    compatible = [r for r in range(768) if r % 256 in remaining and r % 3 != 1]
    assert len(compatible) == 68 and F(len(compatible), 768) == F(17, 192)
    assert data["upper_asymptotic_core_base_density"] == {"numerator": 17, "denominator": 192}
    assert data["positive_exception"] == {"base": 26, "digits_most_first": [6, 14, 7]}
    integer_return(26, [6, 14, 7])
    return {"status": "independent_complete_dyadic_sieve_validation_passed", "graphs": results,
            "totals": {key: sum(r[key] for r in results)
                       for key in ("states", "all_carry_choices", "edges", "singleton_states")},
            "disjoint_dyadic_profiles": 9, "excluded_residue_classes_mod256_except_base26": 30,
            "remaining_mod768_classes_after_mod3_filter": 68,
            "positive_exception_integer_checked": 26,
            "scope": "Exact graph closure and both center conditions at all widths. Remaining classes are not classified as accepting. The density is an upper asymptotic bound, not an attained density."}


def main():
    path = "results/dyadic_core_sieve.json"
    data = json.loads((ROOT/path).read_text())
    for name, expected in data["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected
    report = verify_payload(data)
    sources = (path, "scripts/validate_dyadic_core_sieve.py",
               "scripts/validate_base2906_carry_structure.py", "docs/dyadic-core-base-sieve.md")
    report["sources_sha256"] = {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}
    (ROOT/"results/dyadic_core_sieve_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ("graphs", "sources_sha256")}, indent=2))


if __name__ == "__main__":
    main()
