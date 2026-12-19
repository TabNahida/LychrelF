"""Independently verify split bounds, base congruences, and every digit path."""

from fractions import Fraction
import gzip
from hashlib import sha256
import json
from math import ceil, floor, gcd, isqrt
from pathlib import Path

import validate_dyadic_four_suffixes as raw

ROOT = Path(__file__).resolve().parents[1]
NAME = "results/suffix_seven_split_columns.json"
CHECKPOINT = "results/lattice_checkpoint_verification.json"
CHECKPOINT_SHA = "3448517d3492e81e817cfc0089f34f0a8a03f533d7c839595e05fdac2ed3ad36"


def read(path):
    data = (ROOT/path).read_bytes()
    return json.loads(gzip.decompress(data) if path.endswith(".gz") else data)


def lucas_table(maximum):
    values = [0, 1]
    while len(values) <= maximum:
        values.append(values[-1]-4*values[-2])
    return values


def identity_controls():
    """Verify coefficients behind the induction and independent finite controls."""
    # The row transfer satisfies T^2+7T+16I=0 coefficient by coefficient.
    T = [[-3, 2], [-2, -4]]
    square = [[sum(T[i][k]*T[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    assert [[square[i][j]+7*T[i][j]+16*(i == j) for j in range(2)] for i in range(2)] == [[0, 0], [0, 0]]
    assert [-17*T[0][j]+22*T[1][j] for j in range(2)] == [7, -122]
    assert (-17*(-1)+22*4)//15 == 7 and (-17*11+22*(-14))//15 == -33
    assert (-17*(-7)+22*(-2))//15 == 5
    a, c = -3*(-7)+2*(-2), -2*(-7)-4*(-2)
    assert (-17*a+22*c)//15 == 13
    U = lucas_table(180)
    assert [U[i] for i in (4, 6, 5, 7)] == [-7, 33, 5, 13]
    for t in range(1, 85):
        u, v = U[t], 2*U[t+1]-U[t]
        x, y = U[t+1]-2*U[t], U[t+1]+2*U[t]
        assert U[2*t] == u*v and v*v+15*u*u == 4**(t+1)
        assert U[2*t+1] == x*y and 5*x*x+3*y*y == 8*4**t
        assert u % 2 and v % 2 and x % 2 and y % 2
    # Homogeneous quadratic coefficient tests for the positive invariant.
    for u, v in ((1, 0), (0, 1), (1, 1)):
        assert (v-4*u)**2-v*(v-4*u)+4*v*v == 4*(v*v-u*v+4*u*u)
        x, y = v-2*u, v+2*u
        assert 5*x*x+3*y*y == 8*(v*v-u*v+4*u*u)
    return {"row_transfer_characteristic_identity": True,
            "central_phase_initial_values": [7, -33, 5, 13],
            "lucas_duplication_norm_controls": 84,
            "homogeneous_invariant_coefficient_tests": 3}


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    data = read(NAME)
    assert data["status"] == "seven_edge_split_columns_excluded_at_all_indices"
    assert (data["checkpoint"], data["checkpoint_sha256"]) == (CHECKPOINT, CHECKPOINT_SHA)
    for path, expected in data["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    assert data["candidate_row_schema"] == ["parity", "d", "e", "n", "base"]
    support = read("results/suffix_seven_support.json.gz")
    numeric = read("results/dyadic_seven_numeric.json.gz")
    controls = identity_controls()
    U = lucas_table(160)
    all_split, inputs = [], {}
    for batch in support["batches"]:
        parity = batch["parity"]
        cells, baseline, increments = raw.symbolic_columns(7, parity)
        assert batch["baseline"] == list(baseline)
        assert batch["increments"] == [list(v) for v in increments]
        a, c = baseline[:2]
        for d, e, hexadecimal in batch["rows"]:
            r = (d+(2*a+8*c)//15)//4
            delta = 4**14-(60 if parity == "odd" else 240)*r*r
            assert delta >= 0
            h = isqrt(delta)
            if h*h == delta:
                all_split.append((parity, d))
                inputs[parity, d] = a, c, e, hexadecimal, r, h
    assert [(row["parity"], row["d"]) for row in data["columns"]] == all_split
    candidates, checks, base_positions, total_raw = [], [], 0, 0
    for row in data["columns"]:
        parity, d = row["parity"], row["d"]
        a, c, low, hexadecimal, r, h = inputs[parity, d]
        bits, L = int(hexadecimal, 16), 4**7
        high = low+15*(bits.bit_length()-1)
        assert row["r"] == r and h > 0
        assert (row["minimum_e"], row["maximum_e"], row["support_width"], row["supported_forms"]) == (low, high, bits.bit_length(), bits.bit_count())
        assert sha256(hexadecimal.encode()).hexdigest() == row["support_hex_sha256"]
        A = 8388608 if parity == "odd" else 2097152
        endpoints = [(d+e)//15 for e in (low, high)]
        q_bound = max(A, *(abs(12*r*r-27*r*u+18*u*u-A) for u in endpoints))
        B = 25*q_bound
        assert (row["Q_constant_A"], row["u_endpoints"], row["absolute_Q_bound"]) == (A, endpoints, q_bound)
        bound = row["index_bound"]
        assert (bound["length"], bound["parity"], bound["r"], bound["square_root"],
                bound["discriminant"], bound["absolute_numerator_bound"]) == (7, parity, r, h, h*h, B)
        # Rebuild the norm ceiling from unsimplified factor bounds, using
        # rational arithmetic rather than the producer's simplified formula.
        if r == 0:
            ceiling = Fraction(15*B*B+1) if parity == "odd" else Fraction(5*B*B+3, 8)
        elif parity == "odd":
            product = 4*abs(r)*L*B
            u_bound, v_bound = Fraction(product, h), Fraction(product*(L+h), 2*abs(r)*h)
            ceiling = v_bound*v_bound+15*u_bound*u_bound
            assert [4*r*r, -4*r*L, L*L-h*h] == [4*r*r, -4*r*L, 60*r*r]
        else:
            product = 40*abs(r)*L*B
            y_bound, x_bound = Fraction(product, h), Fraction(product*(L+h), 20*abs(r)*h)
            ceiling = (5*x_bound*x_bound+3*y_bound*y_bound)/8
            assert [400*r*r, 40*r*L, L*L-h*h] == [400*r*r, 40*r*L, 240*r*r]
        offset = 10 if parity == "odd" else 8
        assert bound["power_offset"] == offset
        assert Fraction(bound["right_hand_side"], bound["left_coefficient"]) == ceiling
        maximum, power = -1, 4**offset
        while power <= ceiling:
            maximum += 1
            power *= 4
        assert maximum == bound["maximum_index"]
        assert power*bound["left_coefficient"] == bound["first_excluded_left_hand_side"]
        assert len(row["index_decisions"]) == maximum+1
        P, Q, R, S, scale = 1, -2, 5, -2, 1
        local, supported_positive, raw_count = [], set(), 0
        probes_by_n = {}
        for probe in row["support_grid_probes"]:
            probes_by_n.setdefault(probe["n"], []).append(probe)
        for n in range(maximum+1):
            C, beta, slope = a*P+2*c*R+16*d*scale, a*Q+2*c*S, 16*scale
            t = n+9 if parity == "odd" else n+8
            expected_C = (-U[2*t] if parity == "odd" else U[2*t+1])+64*r*4**n
            assert C == expected_C and C % 2
            decision = row["index_decisions"][n]
            assert (decision["n"], decision["C"], decision["D_at_e_zero"]) == (n, C, beta)
            e_residue = -beta*pow(slope, -1, abs(C)) % abs(C)
            first_e = low+(e_residue-low) % abs(C)
            raw_count += max(0, (high-first_e)//abs(C)+1)
            g = gcd(C, 15*slope)
            right = -beta-slope*low
            assert decision["gcd"] == g
            if right % g:
                assert decision["congruence_solvable"] is False
                assert decision["right_remainder"] == right % g
                assert not probes_by_n.get(n)
            else:
                assert decision["congruence_solvable"] is True
                residue, modulus = decision["j_residue"], decision["j_modulus"]
                assert modulus == abs(C)//g and 0 <= residue < modulus
                assert (15*slope*residue-right) % abs(C) == 0
                actual_probes = probes_by_n.get(n, [])
                assert [probe["j"] for probe in actual_probes] == list(range(residue, bits.bit_length(), modulus))
                assert decision["positions"] == len(actual_probes)
                for probe in actual_probes:
                    j, e = probe["j"], probe["e"]
                    assert e == low+15*j and probe["supported"] == bool(bits >> j & 1)
                    if probe["supported"]:
                        b = -(beta+slope*e)//C
                        assert C*b+beta+slope*e == 0 and probe["base"] == b
                        legal = b >= 2 and (8*b*b+29*b+38) % 2**(2*n+4) == 0
                        assert probe["legal_chain"] == legal
                        if b >= 2:
                            supported_positive.add((n, e, b))
                assert decision["supported_positions"] == sum(probe["supported"] for probe in actual_probes)
                assert decision["candidate_forms"] == sum(probe.get("legal_chain", False) for probe in actual_probes)
                # Independent enumeration in base, not in e or support index.
                endpoints_b = [Fraction(-beta-slope*e, C) for e in (low, high)]
                lower, upper = max(2, ceil(min(endpoints_b))), floor(max(endpoints_b))
                b_modulus = 15*slope//g
                b_residue = (right//g)*pow(C//g, -1, b_modulus) % b_modulus
                first_b = lower+(b_residue-lower) % b_modulus
                for base in range(first_b, upper+1, b_modulus):
                    base_positions += 1
                    e = (-C*base-beta)//slope
                    assert C*base+beta+slope*e == 0 and low <= e <= high and (e-low) % 15 == 0
                    if not bits >> ((e-low)//15) & 1:
                        continue
                    assert (n, e, base) in supported_positive
                    assert base % 16 == 2
                    if (8*base*base+29*base+38) % 2**(2*n+4) == 0:
                        local.append([parity, d, e, n, base])
            P, Q, R, S, scale = (-3*P-4*R+32*scale, -3*Q-4*S-32*scale,
                                 P-4*R+32*scale, Q-4*S-32*scale, 4*scale)
        assert sorted(local) == sorted(row["candidate_forms"])
        assert raw_count == row["raw_e_congruence_positions"]
        total_raw += raw_count
        candidates.extend(local)
        checks.append({"parity": parity, "d": d, "r": r, "split_square_root": h,
                       "supported_forms_excluded": bits.bit_count(), "maximum_index": maximum,
                       "arithmetic_candidates": len(local)})
    candidates.sort()
    assert candidates == data["candidate_forms"]
    pairs = sorted({(n, b) for _, _, _, n, b in candidates})
    assert [list(pair) for pair in pairs] == data["numeric_candidate_pairs"]
    frozen = {(row["n"], row["base"]): row for row in numeric["numeric_frontiers"]}
    assert data["numeric_frontiers"] == [frozen[pair] for pair in pairs]
    accepted, terminal_merges = [], 0
    for frontier in data["numeric_frontiers"]:
        raw.numeric_frontier(frontier)
        assert all(layer["states"] == layer["edges"] for layer in frontier["layers"][:-1])
        terminal_merges += frontier["layers"][-1]["edges"]-frontier["layers"][-1]["states"]
        for case in frontier["accepted"]:
            form = raw.direct_form(tuple(tuple(map(int, carry)) for carry in case["suffix"]), case["parity"])
            accepted.append({"n": case["n"], "base": case["base"], "parity": case["parity"],
                             "width": case["integer_witness"]["width"], "value": case["integer_witness"]["value"],
                             "form": list(form), "norm_leading_coefficient": raw.norm_and_conic(form)[0][0]})
    assert accepted == data["numeric_accepted_summaries_before_column_filter"]
    assert not any((row["parity"], row["form"][2]) in inputs for row in accepted)
    assert data["accepted_split_forms"] == [] and terminal_merges == 6
    counts = {"split_columns": len(checks), "odd_columns": sum(row["parity"] == "odd" for row in checks),
              "even_columns": sum(row["parity"] == "even" for row in checks),
              "supported_forms_excluded": sum(row["supported_forms_excluded"] for row in checks),
              "maximum_index_bound": max(row["maximum_index"] for row in checks),
              "index_cases": sum(row["maximum_index"]+1 for row in checks),
              "raw_e_congruence_positions": total_raw,
              "support_grid_positions": sum(len(row["support_grid_probes"]) for row in data["columns"]),
              "supported_grid_positions": sum(probe["supported"] for row in data["columns"] for probe in row["support_grid_probes"]),
              "arithmetic_candidate_forms": len(candidates), "numeric_candidate_pairs": len(pairs),
              "maximum_candidate_base": max(base for _, base in pairs),
              "numeric_acceptances_before_column_filter": len(accepted), "accepted_split_forms": 0,
              "remaining_seven_edge_forms": support["totals"]["support_size"]-sum(row["supported_forms_excluded"] for row in checks)}
    assert counts == data["counts"]
    assert data["divisor_targets_enumerated"] == data["modular_orbits_used"] == 0
    assert data["index_cutoff_assumed"] is False and data["all_seven_edge_forms_classified"] is False
    sources = [NAME, CHECKPOINT, "scripts/validate_suffix_seven_split_columns.py",
               "scripts/validate_dyadic_four_suffixes.py", "docs/suffix-split-index-bounds.md",
               "results/suffix_seven_support_validation.json", "results/dyadic_seven_numeric_validation.json"]
    report = {"status": "seven_edge_split_column_exclusion_independently_verified",
              "checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
              "imports_new_producer_or_bound_module": False, "identity_controls": controls,
              "columns": checks, "counts": counts, "independent_base_positions": base_positions,
              "raw_numeric_frontiers_replayed": len(pairs), "terminal_merged_edges_checked": terminal_merges,
              "bound_method": "Unsimplified rational bounds on integer factors, followed by the positive Lucas norms.",
              "candidate_method": "Original P,Q,R,S hierarchy coefficients and complete base congruences over exact rational endpoint intervals.",
              "all_split_columns_excluded": True, "all_seven_edge_forms_classified": False,
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}}
    (ROOT/"results/suffix_seven_split_columns_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "counts": counts,
                      "independent_base_positions": base_positions, "terminal_merged_edges_checked": terminal_merges}))


if __name__ == "__main__":
    main()
