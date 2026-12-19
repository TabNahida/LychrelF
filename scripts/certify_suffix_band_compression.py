"""Certify exact five-edge conic-band support and Boolean multiplicities."""

from hashlib import sha256
import gzip
import json
from math import isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.suffix_band_compression import compress_band
from validate_dyadic_four_suffixes import symbolic_columns


def digest(rows):
    return sha256((json.dumps(rows, separators=(",", ":"))+"\n").encode()).hexdigest()


def main():
    batches = []
    for parity in ("odd", "even"):
        groups, baseline, increments = symbolic_columns(5, parity)
        a, c = baseline[:2]
        h, shift = 4*a*a+2*a*c+4*c*c, 2*a+8*c
        radius = isqrt(h)
        band = (-((radius+shift)//15), (radius-shift)//15)
        report = compress_band(baseline, increments, *band)
        report.update(length=5, parity=parity, free_bit_groups=groups,
                      row_norm=h, J_offset=shift, ordered_rows_sha256=digest(report["rows"]))
        assert report["support_size"] == {"odd": 438106, "even": 99593}[parity]
        assert report["word_multiplicity"] == {"odd": 1050956596, "even": 71774797}[parity]
        assert all((15*d+shift)**2 <= h and d % 4 == 2 and (d+e) % 15 == 0 for d, e, _ in report["rows"])
        batches.append(report)
    # An entire older support, rather than just selected points, is a
    # regression control for all multiplicities of the new representation.
    groups, baseline, increments = symbolic_columns(4, "even")
    low = baseline[2]+sum(min(0, d) for d, _ in increments)
    high = baseline[2]+sum(max(0, d) for d, _ in increments)
    control = compress_band(baseline, increments, low, high)
    old = json.loads(gzip.decompress((ROOT/"results/dyadic_four_suffixes.json.gz").read_bytes()))
    previous = next(x for x in old["batches"] if (x["length"], x["parity"]) == (4, "even"))
    assert control["rows"] == sorted(r[:3] for r in previous["norm_bound_rows"]+previous["conic_rows"])
    assert digest(control["rows"]) == previous["ordered_forms_sha256"]
    names = ["docs/suffix-band-compression.md", "lychrelf/suffix_band_compression.py",
             "scripts/certify_suffix_band_compression.py", "scripts/validate_dyadic_four_suffixes.py",
             "results/dyadic_four_suffixes.json.gz", "results/dyadic_four_suffixes_validation.json",
             "docs/dyadic-suffix-nondegeneracy.md", "results/dyadic_suffix_nondegeneracy.json"]
    result = {"status": "exact_five_edge_conic_band_compression_certified",
              "row_order": ["d", "e", "word_multiplicity"], "lattice_index": 60,
              "lattice_increment_coordinates": ["delta_d/4", "(delta_d+delta_e)/15"],
              "canonical_lattice_coset": ["d=2 modulo 4", "d+e=0 modulo 15"],
              "batches": batches,
              "four_edge_even_complete_multiplicity_control": {
                  "support_size": control["support_size"], "word_multiplicity": control["word_multiplicity"],
                  "ordered_rows_sha256": digest(control["rows"])},
              "scope": "Exact affine support and multiplicities for every center-compatible five-edge carry word with the permitted first exit and J^2<=H. This package does not classify integer centers or digit feasibility. The packing algorithm applies to any finite affine Boolean input satisfying its checked lattice conditions.",
              "sources_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in names}}
    output = ROOT/"results/suffix_band_compression.json.gz"
    output.write_bytes(gzip.compress((json.dumps(result, separators=(",", ":"))+"\n").encode(), mtime=0))
    print(json.dumps({"status": result["status"], "support_size": sum(b["support_size"] for b in batches),
                      "word_multiplicity": sum(b["word_multiplicity"] for b in batches), "compressed_bytes": output.stat().st_size}))


if __name__ == "__main__":
    main()
