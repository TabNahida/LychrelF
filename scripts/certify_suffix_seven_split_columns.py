"""Exclude every seven-edge form in a rationally split norm column."""

import gzip
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.suffix_split_index import split_index_bound

CHECKPOINT = "results/lattice_checkpoint_verification.json"
CHECKPOINT_SHA = "3448517d3492e81e817cfc0089f34f0a8a03f533d7c839595e05fdac2ed3ad36"
SUPPORT = "results/suffix_seven_support.json.gz"
NUMERIC = "results/dyadic_seven_numeric.json.gz"
OUTPUT = "results/suffix_seven_split_columns.json"


def read(path):
    data = (ROOT/path).read_bytes()
    return json.loads(gzip.decompress(data) if path.endswith(".gz") else data)


def sequences(a, c, d, maximum):
    C = [a+10*c+16*d, 9*a+26*c+64*d, 49*a+170*c+256*d]
    D = [-2*a-4*c, -18*a-52*c, 30*a-84*c]
    for _ in range(3, maximum+1):
        C.append(64*C[-3]+12*C[-2]-3*C[-1])
        D.append(64*D[-3]+12*D[-2]-3*D[-1])
    return C, D


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    support, numeric = read(SUPPORT), read(NUMERIC)
    assert support["status"] == "complete_seven_edge_affine_band_support_certified"
    assert numeric["status"] == "positive_norm_seven_edge_numeric_branch_certified"
    assert read("results/suffix_seven_support_validation.json")["status"] == "complete_seven_edge_support_independently_verified"
    assert read("results/dyadic_seven_numeric_validation.json")["status"] == "positive_norm_seven_edge_branch_independently_verified"
    columns, candidates = [], []
    for batch in support["batches"]:
        parity, (a, c) = batch["parity"], batch["baseline"][:2]
        shift = (2*a+8*c)//15
        A = 8388608 if parity == "odd" else 2097152
        for d, minimum, hexadecimal in batch["rows"]:
            r = (d+shift)//4
            if split_index_bound(7, parity, r, 1) is None:
                continue
            bits = int(hexadecimal, 16)
            width = bits.bit_length()
            maximum = minimum+15*(width-1)
            endpoints = [(d+e)//15 for e in (minimum, maximum)]
            q_bound = max(A, *(abs(12*r*r-27*r*u+18*u*u-A) for u in endpoints))
            bound = split_index_bound(7, parity, r, 25*q_bound)
            C, D = sequences(a, c, d, bound["maximum_index"])
            decisions, probes, local_candidates, raw_positions = [], [], [], 0
            for n in range(bound["maximum_index"]+1):
                coefficient, constant, scale = C[n], D[n], 16*4**n
                modulus = abs(coefficient)
                assert coefficient % 2 and (constant+2*coefficient) % 16 == 0
                e_residue = -constant*pow(scale, -1, modulus) % modulus
                first_e = minimum+(e_residue-minimum) % modulus
                raw_positions += max(0, (maximum-first_e)//modulus+1)
                common = gcd(15*scale, modulus)
                right = -constant-scale*minimum
                if right % common:
                    decisions.append({"n": n, "C": coefficient, "D_at_e_zero": constant,
                                      "gcd": common, "congruence_solvable": False,
                                      "right_remainder": right % common})
                    continue
                j_modulus = modulus//common
                residue = (right//common)*pow(15*scale//common, -1, j_modulus) % j_modulus
                count, supported, accepted = 0, 0, 0
                for j in range(residue, width, j_modulus):
                    count += 1
                    e = minimum+15*j
                    present = bool(bits >> j & 1)
                    probe = {"n": n, "j": j, "e": e, "supported": present}
                    if present:
                        supported += 1
                        numerator = constant+scale*e
                        assert numerator % coefficient == 0
                        base = -numerator//coefficient
                        assert base % 16 == 2
                        legal = base >= 2 and (8*base*base+29*base+38) % (1 << (2*n+4)) == 0
                        probe.update({"base": base, "legal_chain": legal})
                        if legal:
                            row = [parity, d, e, n, base]
                            candidates.append(row)
                            local_candidates.append(row)
                            accepted += 1
                    probes.append(probe)
                decisions.append({"n": n, "C": coefficient, "D_at_e_zero": constant,
                                  "gcd": common, "congruence_solvable": True,
                                  "j_residue": residue, "j_modulus": j_modulus,
                                  "positions": count, "supported_positions": supported,
                                  "candidate_forms": accepted})
            columns.append({"parity": parity, "d": d, "r": r,
                            "minimum_e": minimum, "maximum_e": maximum, "support_width": width,
                            "supported_forms": bits.bit_count(),
                            "support_hex_sha256": sha256(hexadecimal.encode()).hexdigest(),
                            "Q_constant_A": A, "u_endpoints": endpoints, "absolute_Q_bound": q_bound,
                            "index_bound": bound, "index_decisions": decisions,
                            "raw_e_congruence_positions": raw_positions,
                            "support_grid_probes": probes, "candidate_forms": local_candidates})
    candidates.sort()
    pairs = sorted({(n, base) for _, _, _, n, base in candidates})
    lookup = {(row["n"], row["base"]): row for row in numeric["numeric_frontiers"]}
    selected = [lookup[pair] for pair in pairs]
    assert all(all(layer["edges"] == layer["states"] for layer in row["layers"][:-1]) for row in selected)
    accepted = [row for row in numeric["acceptance_summaries"] if (row["n"], row["base"]) in set(pairs)]
    keys = {(row["parity"], row["d"]) for row in columns}
    remaining = [row for row in accepted if (row["parity"], row["form"][2]) in keys]
    assert remaining == []
    counts = {"split_columns": len(columns), "odd_columns": sum(row["parity"] == "odd" for row in columns),
              "even_columns": sum(row["parity"] == "even" for row in columns),
              "supported_forms_excluded": sum(row["supported_forms"] for row in columns),
              "maximum_index_bound": max(row["index_bound"]["maximum_index"] for row in columns),
              "index_cases": sum(len(row["index_decisions"]) for row in columns),
              "raw_e_congruence_positions": sum(row["raw_e_congruence_positions"] for row in columns),
              "support_grid_positions": sum(len(row["support_grid_probes"]) for row in columns),
              "supported_grid_positions": sum(probe["supported"] for row in columns for probe in row["support_grid_probes"]),
              "arithmetic_candidate_forms": len(candidates), "numeric_candidate_pairs": len(pairs),
              "maximum_candidate_base": max(base for _, base in pairs),
              "numeric_acceptances_before_column_filter": len(accepted), "accepted_split_forms": len(remaining),
              "remaining_seven_edge_forms": support["totals"]["support_size"]-sum(row["supported_forms"] for row in columns)}
    assert (counts["split_columns"], counts["supported_forms_excluded"], counts["support_grid_positions"],
            counts["supported_grid_positions"], len(candidates), len(pairs)) == (48, 1400796, 102, 88, 52, 28)
    sources = [CHECKPOINT, SUPPORT, "results/suffix_seven_support_validation.json", NUMERIC,
               "results/dyadic_seven_numeric_validation.json", "results/suffix_primitive_conics_validation.json",
               "docs/suffix-split-index-bounds.md", "lychrelf/suffix_split_index.py",
               "scripts/certify_suffix_seven_split_columns.py", "tests/test_suffix_split_index.py"]
    report = {"status": "seven_edge_split_columns_excluded_at_all_indices",
              "checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
              "theorem_scope": "Every canonical suffix length k>=2 and every rationally split nonpositive norm column has the stated explicit index bound once |C_n| is bounded.",
              "classification_scope": "All 1,400,796 supported forms in all 48 rationally split seven-edge columns are excluded for every nonnegative hierarchy index and every base.",
              "columns": columns, "candidate_row_schema": ["parity", "d", "e", "n", "base"],
              "candidate_forms": candidates, "numeric_candidate_pairs": [list(pair) for pair in pairs],
              "numeric_frontiers": selected, "numeric_accepted_summaries_before_column_filter": accepted,
              "accepted_split_forms": remaining, "counts": counts,
              "divisor_targets_enumerated": 0, "modular_orbits_used": 0, "index_cutoff_assumed": False,
              "all_seven_edge_forms_classified": False,
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}}
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "counts": counts}))


if __name__ == "__main__":
    main()
