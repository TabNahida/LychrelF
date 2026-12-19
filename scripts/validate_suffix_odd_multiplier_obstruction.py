"""Independently check multiplier roots using binomial algebra and raw rows."""

from fractions import Fraction
import gzip
from hashlib import sha256
import json
from math import comb, gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NAME = "results/suffix_odd_multiplier_obstruction.json"
CHECKPOINT = "results/guard_checkpoint_verification.json"
CHECKPOINT_SHA = "cd8bdb5f31f13395dd0383ea4e4a3b375356f410870701a67b03ce12314beae2"


def binomial_multiplier(ell, z):
    return sum(Fraction(comb(ell, i)*(-15)**((i-1)//2), 2**(ell-1))*z**i
               *(4-15*z*z)**((ell-i)//2) for i in range(1, ell+1, 2))


def independent_roots(k, parity):
    scale, budget = 2**(2*k), 2*k-(2 if parity == "odd" else 3)
    phase = 2*k+(4 if parity == "odd" else 3)
    rows = []
    for ell in range(3, budget+1, 2):
        denominator, h = 2, 1
        while ell*h <= budget:
            for p in range(-denominator, denominator+1):
                if not p % 2 or 15*p*p >= 4*denominator*denominator:
                    continue
                value = binomial_multiplier(ell, Fraction(p, denominator))
                r = value*scale/(4 if parity == "odd" else -8)
                assert r.denominator == 1
                r = int(r)
                delta = scale*scale-(60 if parity == "odd" else 240)*r*r
                if delta < 0:
                    continue
                residue = next(n for n in range(ell) if (2*n+phase) % ell == 0)
                rows.append({"parity": parity, "length": k, "multiplier": ell,
                             "root_numerator": p, "root_denominator_exponent": h,
                             "r": r, "discriminant": delta, "split": isqrt(delta)**2 == delta,
                             "index_residue": residue, "index_modulus": ell})
            denominator, h = 2*denominator, h+1
    return rows


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    data = json.loads((ROOT/NAME).read_text())
    for name, expected in data["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    assert (data["checkpoint"], data["checkpoint_sha256"]) == (CHECKPOINT, CHECKPOINT_SHA)
    checkpoint = json.loads((ROOT/CHECKPOINT).read_text())
    bindings = []
    for key in ("current_implementation_sha256", "auxiliary_sources_sha256", "configuration_sha256",
                "proof_documents_sha256", "artifacts_sha256"):
        bindings.extend(checkpoint[key].items())
    for key in ("test_summary", "repository_audit", "verification_script", "previous_checkpoint"):
        bindings.append((checkpoint[key], checkpoint[key+"_sha256"]))
    bindings.append((checkpoint["full_test_suite"]["log"], checkpoint["full_test_suite"]["log_sha256"]))
    prior = checkpoint["previous_checkpoint_preservation"]
    bindings.append((prior["manifest"], prior["manifest_sha256"]))
    assert len(bindings) == data["preserved_non_overview_bindings"] == 864
    for path, expected in bindings:
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    # A degree-ell polynomial is identified exactly at ell+1 rational points.
    polynomial_checks = 0
    for ell in range(3, 12, 2):
        coefficients = data["polynomial_coefficients"][str(ell)]
        assert len(coefficients) == ell+1 and coefficients[-1] == (-15)**((ell-1)//2)
        assert coefficients[1] == ell and all(c == 0 for c in coefficients[::2])
        for i in range((ell+1)//2):
            assert coefficients[2*i+1] % 15**i == 0
        for z in map(Fraction, range(ell+1)):
            assert sum(c*z**i for i, c in enumerate(coefficients)) == binomial_multiplier(ell, z)
            polynomial_checks += 1
    support = json.loads(gzip.decompress((ROOT/"results/suffix_seven_support.json.gz").read_bytes()))
    split = json.loads((ROOT/"results/suffix_seven_split_columns.json").read_text())
    split_keys = {(row["parity"], row["d"]) for row in split["columns"]}
    roots, nonsplit = [], {}
    for batch in support["batches"]:
        parity = batch["parity"]
        # Reconstruct canonical row coefficients by their original transfer.
        a, c = (-1, 4) if parity == "odd" else (-7, -2)
        for _ in range(7-(parity == "even")):
            a, c = -3*a+2*c, -2*a-4*c
        assert [a, c] == batch["baseline"][:2]
        lookup = {d: (low, int(hx, 16)) for d, low, hx in batch["rows"]}
        for root in independent_roots(7, parity):
            d = 4*root["r"]-(2*a+8*c)//15
            low, bits = lookup[d]
            row = dict(root, d=d, supported_forms=bits.bit_count())
            assert root["split"] == ((parity, d) in split_keys)
            if root["split"]:
                row["disposition"] = "already_excluded_split_column"
            else:
                P, Q, R, S, scale = 1, -2, 5, -2, 1
                residues = []
                for n in range(6):
                    C, D = a*P+2*c*R+16*d*scale, a*Q+2*c*S+16*low*scale
                    if n < 3:
                        residues.append([C % 3, D % 3])
                    else:
                        assert residues[n-3] == [C % 3, D % 3]
                    P, Q, R, S, scale = (-3*P-4*R+32*scale, -3*Q-4*S-32*scale,
                                         P-4*R+32*scale, Q-4*S-32*scale, 4*scale)
                # The exact C,D recurrence reduces to term[n+3]=term[n].
                assert [64 % 3, 12 % 3, -3 % 3] == [1, 0, 0]
                assert root["multiplier"] == 3 and root["r"] % 3 == 0
                assert residues[root["index_residue"]] == [0, 1]
                row.update({"disposition": "already_forbidden_modulo_three_progression",
                            "initial_C_D_residues_mod3": residues})
                nonsplit[parity, d] = bits.bit_count()
            roots.append(row)
    assert roots == data["seven_edge_roots"]
    longer = [row for parity in ("odd", "even") for row in independent_roots(9, parity)
              if row["multiplier"] == 5 and not row["split"]]
    assert longer == data["length_nine_nonsplit_quintic_possibilities"] and len(longer) == 4
    length_controls = 0
    for k in range(2, 9):
        for parity in ("odd", "even"):
            for root in independent_roots(k, parity):
                assert root["split"] or root["multiplier"] == 3 and root["r"] % 3 == 0
                length_controls += 1
    # Check the cubic factorization and the bound from unsimplified factors.
    U = [0, 1]
    for _ in range(1, 170):
        U.append(U[-1]-4*U[-2])
    cubic_controls = 0
    for root in roots:
        if root["multiplier"] != 3:
            continue
        p, h = root["root_numerator"], root["root_denominator_exponent"]
        denominator = 2**h
        phase = 18 if root["parity"] == "odd" else 17
        for n in range(root["index_residue"], 72, 3):
            m = (2*n+phase)//3
            assert m > h
            H, A = 2**(m-h), U[m]
            X = A-p*H
            Y = 15*A*A+15*p*A*H+(15*p*p-3*denominator*denominator)*H*H
            C = (-1 if root["parity"] == "odd" else 1)*U[2*n+phase]+64*root["r"]*4**n
            assert C == (1 if root["parity"] == "odd" else -1)*X*Y and C % 2
            B, J = abs(C), 3*(15*p*p-denominator*denominator)
            assert 0 < abs(X) <= B and 0 < abs(Y) <= B and J != 0
            assert J*J*H*H <= (30*abs(J)+2025*p*p)*B*B+2*abs(J)*B
            cubic_controls += 1
    # Independent expansion of the quartic and its resolvent coefficients.
    quartic_controls = 0
    for r in (1, -1, 753, -1416, 2112):
        L = 4**7
        b, c, d, e = Fraction(-2*L, r), 30, Fraction(30*L, r), 225
        resolvent = [4*c*e-b*b*e-d*d, b*d-4*e, -c, 1]
        tail = Fraction(900)-Fraction(60*L*L, r*r)
        assert resolvent == [30*tail, tail-1800, -30, 1]
        for u, v in ((1, 0), (0, 1), (1, 1), (-2, 3), (5, -7)):
            expanded = r*v**4-2*L*u*v**3+30*r*u*u*v*v+30*L*u**3*v+225*r*u**4
            assert expanded == r*(v*v+15*u*u)**2-2*L*u*v*(v*v-15*u*u)
            quartic_controls += 1
    counts = {"root_records": len(roots), "already_split_root_records": sum(row["split"] for row in roots),
              "nonsplit_root_records": sum(not row["split"] for row in roots), "nonsplit_columns": len(nonsplit),
              "forms_in_affected_nonsplit_columns": sum(nonsplit.values()),
              "odd_forms_in_affected_columns": sum(v for (p, _), v in nonsplit.items() if p == "odd"),
              "even_forms_in_affected_columns": sum(v for (p, _), v in nonsplit.items() if p == "even"),
              "newly_excluded_all_index_forms": 0,
              "remaining_unresolved_seven_edge_forms": split["counts"]["remaining_seven_edge_forms"]}
    assert counts == data["counts"]
    assert not data["length_nine_support_or_digit_feasibility_asserted"]
    assert not data["all_possible_factorizations_classified"] and not data["all_nonsplit_seven_edge_forms_excluded"]
    assert data["divisor_targets_enumerated"] == data["new_modular_orbits_computed"] == 0
    sources = [NAME, CHECKPOINT, "scripts/validate_suffix_odd_multiplier_obstruction.py",
               "docs/suffix-odd-multiplier-obstruction.md"]
    report = {"status": "unshifted_odd_multiplier_obstruction_independently_verified",
              "imports_new_producer_or_multiplier_module": False,
              "method": "Binomial expansion, complete proved denominator domain, original canonical row and hierarchy recurrences.",
              "preserved_non_overview_bindings": len(bindings), "counts": counts,
              "polynomial_identity_evaluation_checks": polynomial_checks,
              "length_two_through_eight_root_controls": length_controls,
              "cubic_factor_and_growth_controls": cubic_controls,
              "quartic_expansion_controls": quartic_controls,
              "length_nine_algebraic_possibilities": len(longer),
              "new_all_index_seven_edge_exclusions": False,
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}}
    (ROOT/"results/suffix_odd_multiplier_obstruction_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "counts": counts}))


if __name__ == "__main__":
    main()
