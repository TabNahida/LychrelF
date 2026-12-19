#!/usr/bin/env python3
"""Read-only audit accompanying the independent valuation-three mathematical review."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import gzip
import json

ROOT = Path(__file__).resolve().parents[1]
LOCAL = "results/odd_valuation_three_local_windows_validation.json"
MEMORY = "results/odd_valuation_three_memory_window_validation.json"
CERTIFICATE = "results/odd_valuation_three_local_windows_certificate.json.gz"
NOTE = "docs/odd-valuation-three-local-memory-mathematical-review.md"
REPORT = "results/odd_valuation_three_local_memory_mathematical_review.json"


def digest(path):
    return sha256((ROOT / path).read_bytes()).hexdigest()


def bound_sources(record):
    for name, expected in record["source_sha256"].items():
        assert digest(name) == expected, name
    return len(record["source_sha256"])


def add(*xs):
    return tuple(sum(entries) for entries in zip(*xs))


def mul(k, x):
    return tuple(k * v for v in x)


def sub(x, y):
    return add(x, mul(-1, y))


def normalized(row):
    a, d, e, f, p = row
    return (a, d, e, add(p, (0, e-f)))


def audit_saved_local(data, report):
    cases = data["cases"] + data["length_one_seed_cases"]
    expected_counts = [[8,16,24,28,28,26,38,24,0], [16,64,144,280,80,48,0],
                       [8,16,24,4,8,8], [16,64,144,40,72,48]]
    assert [case["state_domain_counts"] for case in cases] == expected_counts
    assert report["state_domain_counts"] == expected_counts
    assert sum(map(len, expected_counts)) == report["complete_layers"] == 28
    assert sum(map(sum, expected_counts)) == report["state_domain_records"] == 1276
    for case in cases:
        assert case["parameter_domain"] == [3, None]
        depth = case["inverse_rows"]
        expected_initial = set()
        for bits in product((0, 1), repeat=depth+1):
            stack = []
            for j in range(depth):
                e, f = (bits[-1] if j+1 == depth else 1), bits[j]
                stack.append((0, 0, e, f, (1, -1-e+f)))
            expected_initial.add(tuple(stack))
        actual_initial = set()
        for row in case["layers"][0]:
            assert row["domains"] == [[3, None]]
            actual_initial.add(tuple((*q[:4], tuple(q[4])) for q in row["stack"]))
        assert actual_initial == expected_initial
    for index, (inner, second) in enumerate((
        ((1,0,0,(16,-8)), (16,-4)), ((0,0,1,(16,1)), (12,4)))):
        assert cases[index]["layers"][-1] == []
        for row in cases[index]["layers"][-2]:
            assert normalized(row["stack"][0]) == inner
            assert normalized(row["stack"][1])[3] == second
    for index, depth in ((2, 2), (3, 3)):
        expected = set()
        mids = [((0,0,e,(4,0)),) for e in (0,1)] if depth == 2 else [
            ((0,0,1,(4,0)), (a,d,e,(6,3)))
            for a,d in ((0,1),(1,0),(1,1)) for e in (0,1)]
        for middle in mids:
            normalized_stack = ((0,0,1,(16,1)),) + middle
            for flags in product((0,1), repeat=depth):
                expected.add(tuple((a,d,e,f,add(rho,(0,f-e)))
                                   for (a,d,e,rho),f in zip(normalized_stack,flags)))
        actual = set()
        for row in cases[index]["layers"][-1]:
            assert row["domains"] == [[3, None]]
            actual.add(tuple((*q[:4], tuple(q[4])) for q in row["stack"]))
        assert actual == expected
    # Replay the saved universal P3 witness using its actual target bits.
    witness = data["length_three_double_local_survivor"]
    path = witness["stack_path"]
    refs, heights, m, b = witness["reference_normalized"], witness["heights"], (8,1), (16,3)
    margin_count = 0
    for j, (source, target) in enumerate(zip(path, path[1:])):
        y = add(refs[j], refs[j+1], mul(heights[j]+heights[j+1], m))
        for row, following in zip(source, target):
            a,d,e,f,p = row
            A,D,E,Fbit,pnext = following
            twice_x = add(y, mul(-1,p), (0,-a-D-e), mul(A+d+E,b))
            assert all(v % 2 == 0 for v in twice_x)
            x = tuple(v//2 for v in twice_x)
            u, v = add(x,(0,a),mul(-A,b)), add(x,(0,D),mul(-d,b))
            low = add(u,v,(0,e),mul(-E,b))
            assert add(u,v,(0,Fbit),mul(-f,b)) == tuple(pnext)
            assert add(low,p) == y
            top = add(b,(0,-1))
            margins = [x, sub(mul(2,top),x)]
            for digit in (p,u,v,low,pnext):
                margins += [tuple(digit), sub(top,digit)]
            for slope, intercept in margins:
                assert slope >= 0 and 3*slope+intercept >= 0
            margin_count += len(margins)
            y = x
    assert margin_count == 192
    assert report["mutation_rejections"] == ["missing_case", "missing_state", "finite_parameter_cap",
        "changed_reference", "false_uniform_entry_scope", "corrupted_survivor", "omitted_P1_seed"]
    return dict(saved_layers=28, saved_state_domain_records=1276,
                exact_raw_P1_seed_sizes=[8,48], universal_P3_witness_edges=16,
                universal_P3_witness_affine_margins=margin_count,
                complete_products_replayed_by_this_review=False)


def independent_minimum_margins():
    # Coordinates: (m, S, r, s, c, constant).
    m, S, r, s, c, one = [tuple(F(i == j) for i in range(6)) for j in range(6)]
    lo = mul(F(1,16), add(mul(11,m), S, mul(8,one)))
    hi = mul(F(1,32), add(mul(23,m), mul(-1,S), mul(-12,one)))
    r1, r2, r3 = add(mul(2,m),mul(-2,r),mul(-1,c)), add(mul(4,r),mul(2,c),mul(-2,m)), \
        add(mul(6,m),mul(-8,r),mul(-4,c))
    alpha = mul(F(1,2),add(mul(5,m),mul(2,one),mul(-4,r),mul(-2,c),mul(-1,s)))
    beta = mul(F(1,2),add(mul(8,r),mul(-5,m),mul(4,c),s,mul(-4,one)))
    gamma = mul(F(1,2),add(mul(15,m),mul(6,one),mul(-16,r),mul(-8,c),mul(-1,s)))
    fourth = mul(F(1,2),add(mul(32,r),mul(16,c),s,mul(-23,m),mul(-8,one)))
    expressions = [("radial_width",sub(hi,lo),True)]
    for name, x in (("r1",r1),("r2",r2)):
        expressions += [(name+"_above_half",sub(x,mul(F(1,2),m)),True),
                        (name+"_below_m",sub(m,x),True)]
    expressions += [("r3_positive",r3,True),("r3_below_half",sub(mul(F(1,2),m),r3),True)]
    for h in (-3,-1,1,3):
        rho = add(r,mul(F(1,2),s),mul(F(h,2),m))
        if h == -3:
            expressions.append(("height_minus3_excluded",sub(mul(-1,one),rho),True))
        elif h == 3:
            expressions.append(("height_plus3_excluded",sub(rho,add(mul(2,m),one)),True))
        else:
            expressions += [(f"height_{h}_positive",rho,True),
                            (f"height_{h}_below_2m",sub(mul(2,m),rho),True)]
    for name, x, lower, upper in (("alpha",alpha,add(m,mul(2,one)),add(mul(2,m),mul(-1,one))),
                                  ("beta",beta,one,add(m,mul(-2,one))),
                                  ("gamma",gamma,add(m,mul(2,one)),add(mul(2,m),mul(-1,one)))):
        expressions += [(name+"_interior_low",sub(x,lower),False),
                        (name+"_interior_high",sub(upper,x),False)]
    expressions.append(("fourth_difference",sub(mul(-2,one),fourth),False))
    bounds = [("alpha",alpha,mul(F(1,16),add(mul(17,m),mul(-7,S),mul(12,one))),
               mul(F(1,8),add(mul(9,m),mul(3,S)))),
              ("beta",beta,mul(F(1,4),sub(m,S)),mul(F(1,8),add(mul(3,m),mul(3,S),mul(-12,one)))),
              ("gamma",gamma,mul(F(1,4),add(mul(7,m),mul(-1,S),mul(8,one))),add(mul(2,m),mul(-1,one)))]
    for name, x, lower, upper in bounds:
        expressions += [(name+"_stated_low",sub(x,lower),False),
                        (name+"_stated_high",sub(upper,x),False)]
    certificates = []
    for name, expression, strict in expressions:
        # Minimize first, unlike the author's enumeration of all eight endpoints.
        radial = lo if expression[2] >= 0 else hi
        memory_sign = -1 if expression[3] >= 0 else 1
        carry = 0 if expression[4] >= 0 else 1
        A = expression[0] + expression[2]*radial[0]
        B = expression[1] + expression[2]*radial[1] + expression[3]*memory_sign
        C = expression[5] + expression[2]*radial[5] + expression[4]*carry
        coefficients = (9*A+B, A, 33*A+B+C)
        assert min(coefficients) >= 0 and (not strict or coefficients[-1] > 0)
        certificates.append(dict(margin=name, strict=strict,
                                 minimum_u_v_constant=list(map(str,coefficients))))
    assert len(certificates) == 26
    return certificates


def main():
    local, memory = json.loads((ROOT/LOCAL).read_text()), json.loads((ROOT/MEMORY).read_text())
    certificate = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    bindings = sum(bound_sources(record) for record in (local,memory,certificate))
    assert local["certificate_sha256"] == digest(CERTIFICATE)
    assert local["preserved_non_overview_direct_bindings"] == 2242
    assert local["preserved_unique_non_overview_paths"] == 2229
    saved = audit_saved_local(certificate,local)
    margins = independent_minimum_margins()
    assert memory["summary"] == dict(margin_types=26, exact_endpoint_margins=208,
                                     selected_complete_raw_windows=456, raw_columns=1824)
    sources = [NOTE, "scripts/review_odd_valuation_three_local_memory.py", LOCAL, MEMORY, CERTIFICATE,
               "docs/odd-valuation-three-local-windows.md", "docs/odd-valuation-three-memory-window.md",
               "docs/odd-noncritical-growth.md", "docs/odd-single-critical-depth.md",
               "docs/odd-pulse-memory.md", "docs/odd-pulse-lifted-memory.md"]
    result = dict(status="independent_mathematical_review_passed_no_unresolved_gap_found",
                  source_bindings_verified=bindings, saved_local_audit=saved,
                  independent_affine_minimum_certificates=margins,
                  incoming_reset_reviewed=True, critical_spacing_and_boundary_indexing_reviewed=True,
                  exact_inner_row_deletion_reviewed=True, lifted_memory_rederived=True,
                  parity_free_window_and_antipodal_scope_reviewed=True,
                  global_P1_extinction_asserted=False, historical_producers_replayed=False,
                  reviewed_reports_rewritten=False, proof_assistant_formalization_asserted=False,
                  source_sha256={path:digest(path) for path in sources})
    (ROOT/REPORT).write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps(dict(status=result["status"],source_bindings_verified=bindings,
                          independent_affine_minima=len(margins),witness_edges=16),sort_keys=True))


if __name__ == "__main__":
    main()
