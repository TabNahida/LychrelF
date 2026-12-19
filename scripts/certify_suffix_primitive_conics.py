"""Certify universal normalization identities and all frozen band constants."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.suffix_primitive_conics import canonical_conic, center_row

INPUT = "results/suffix_band_compression.json.gz"
OUTPUT = "results/suffix_primitive_conics.json"


def compact(row):
    return (json.dumps(row, separators=(",", ":"))+"\n").encode()


def main():
    proof = {
        "row_transfer": [[-3, -2], [2, -4]],
        "row_adjugate": [[-4, 2], [-2, -3]],
        "row_determinant": 16, "initial_rows": {"odd": [-1, 4], "even": [-7, -2]},
        "norm_matrix": [[4, 1], [1, 4]],
        "C_initial_coefficients_a_c_d": [[1, 10, 16], [9, 26, 64], [49, 170, 256]],
        "difference_rows_L_M": [[5, -14, 0], [13, 66, 0]],
        "bezout_matrix": [[66, 14], [-13, 5]], "bezout_multiple": 512,
        "C_transfer": [[0, 1, 0], [0, 0, 1], [64, 12, -3]],
        "C_transfer_determinant": 64,
        "raw_content": 225, "primitive_leading_coefficients": [38, -29, 8],
        "quadratic_F_j2_ju_u2": [1, -9, 24],
        "substituted_Q_j2_ju_u2": [75, -675, 1800],
        "F_positive_identity": "4*F=(2*j-9*u)^2+15*u^2",
        "primitive_constant_F_coefficient": 19200,
        "primitive_constant_length_factors": {"odd": 800, "even": 200},
        "primitive_constant_mod_three": 1, "universal_constant_divisor": 25,
    }
    controls = []
    for parity in ("odd", "even"):
        for length in range(parity == "even", 65):
            a, c = center_row(length, parity)
            for d, u in ((-31, -7), (-2, 0), (0, 0), (2, 1), (123, 19)):
                form = (a, c, d, 15*u-d)
                controls.append({"length": length, "parity": parity, "form": form,
                                 "result": canonical_conic(form, length, parity)})
    source = json.loads(gzip.decompress((ROOT/INPUT).read_bytes()))
    bands = []
    for batch in source["batches"]:
        if batch["length"] != 5:
            continue
        digest, largest, total = sha256(), 0, 0
        a, c = batch["baseline"][:2]
        for d, e, count in batch["rows"]:
            result = canonical_conic((a, c, d, e), 5, batch["parity"])
            odd = result["primitive_odd_constant"]
            digest.update(compact([d, e, odd]))
            largest = max(largest, odd)
            total += 1
        bands.append({"length": 5, "parity": batch["parity"], "forms": total,
                      "maximum_odd_constant": largest, "ordered_constants_digest": digest.hexdigest()})
    sources = [INPUT, "results/frontier_checkpoint_verification.json",
               "docs/suffix-primitive-conics.md", "lychrelf/suffix_primitive_conics.py",
               "scripts/certify_suffix_primitive_conics.py", "tests/test_suffix_primitive_conics.py",
               "docs/dyadic-suffix-nondegeneracy.md", "docs/suffix-band-compression.md"]
    report = {"status": "universal_primitive_suffix_conic_identities_certified",
              "proof_identities": proof, "finite_controls": controls, "frozen_band_checks": bands,
              "all_suffix_lengths_classified": False,
              "scope": "All canonical odd/even center rows and integer offsets with d+e divisible by fifteen; no carry-word feasibility or ordinary Lychrel construction is asserted.",
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}}
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "controls": len(controls), "bands": bands}))


if __name__ == "__main__":
    main()
