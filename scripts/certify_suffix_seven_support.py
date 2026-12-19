"""Certify seven-edge support under the unchanged 32 MiB frontier cap."""

import gzip
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import certify_dyadic_four_suffixes as raw
from lychrelf.suffix_lattice_support import (
    PayloadCapExceeded, merge_canonical_rows, prefix_lattice_support,
)

CHECKPOINT = "results/resolution_checkpoint_verification.json"
CHECKPOINT_SHA = "a4c3fbd3b4ea9b0b521c777ee9eeafef507928d35541f44f866bc3ea7464a2ec"
OUTPUT = "results/suffix_seven_support.json.gz"
CAP = 32*1024**2


def affine(parity):
    baseline = raw.center_numerator(raw.word(7, parity, 0), parity)
    increments = []
    for i in range(len(raw.variables(7, parity))):
        changed = raw.center_numerator(raw.word(7, parity, 1 << i), parity)
        assert changed[:2] == baseline[:2]
        increments.append([changed[2]-baseline[2], changed[3]-baseline[3]])
    return baseline, increments


def word_counts(baseline, increments, band):
    offset, vectors = baseline[2], []
    for u, _ in increments:
        if u < 0:
            offset, u = offset+u, -u
        vectors.append(u//4)
    width, bits = len(increments)+1, 1
    for delta in vectors:
        bits += bits << (width*delta)
    mask = (1 << width)-1
    counts = [[d, (bits >> (width*((d-offset)//4))) & mask]
              for d in range(band[0], band[1]+1, 4)]
    return {"column_word_counts": counts, "word_multiplicity": sum(count for _, count in counts),
            "word_count_field_bits": width, "word_count_packed_bytes": (bits.bit_length()+7)//8}


def failed_probe(baseline, increments, band, **options):
    try:
        result = prefix_lattice_support(baseline, increments, *band, **options)
    except PayloadCapExceeded as error:
        return {"band": band, "options": options, **error.evidence}
    return {"band": band, "options": options, "complete": True,
            "support_size": result["support_size"], "stages": result["stages"],
            "peak_packed_frontier_bytes": result["peak_packed_frontier_bytes"]}


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    batches = []
    for parity in ("odd", "even"):
        baseline, increments = affine(parity)
        a, c, d0, e0 = baseline
        h, shift = 4*a*a+2*a*c+4*c*c, 2*a+8*c
        root = isqrt(h)
        raw_band = [-((root+shift)//15), (root-shift)//15]
        band = [raw_band[0]+(d0-raw_band[0]) % 4, raw_band[1]-(raw_band[1]-d0) % 4]
        failures = [failed_probe(baseline, increments, band, order="descending_x", compress=False),
                    failed_probe(baseline, increments, band, order="reverse", compress=False),
                    failed_probe(baseline, increments, band, order="dyadic", compress=False)]
        if parity == "odd":
            failures.append(failed_probe(baseline, increments, band, order="dyadic", compress=True))
            # Narrowing d alone leaves the remaining-x envelope dominant.
            # Retain every attempted two-, four-, and eight-piece cover.
            columns = (band[1]-band[0])//4+1
            for count in (2, 4, 8):
                for i in range(count):
                    piece = [band[0]+4*(columns*i//count), band[0]+4*(columns*(i+1)//count-1)]
                    failures.append({"partition_count": count, "partition_index": i,
                                     **failed_probe(baseline, increments, piece, order="dyadic", compress=True)})
            assert all(not row["complete"] for row in failures)
        fixed_ids = [2, 8, 10] if parity == "odd" else []
        accumulator, partitions, union_peak = {}, [], 0
        for mask in range(1 << len(fixed_ids)):
            fixed = {i: (mask >> j) & 1 for j, i in enumerate(fixed_ids)}
            result = prefix_lattice_support(baseline, increments, *band, fixed=fixed)
            union_peak = max(union_peak, merge_canonical_rows(accumulator, result.pop("rows")))
            partitions.append({"mask": mask, **result})
        rows = [[d, e, hex(bits)] for d, (e, bits) in sorted(accumulator.items())]
        size = sum(bits.bit_count() for e, bits in accumulator.values())
        assert size == (167820093 if parity == "odd" else 37639011)
        assert [d for d, _, _ in rows] == list(range(band[0], band[1]+1, 4))
        constant, bound = (8388608, 8388608) if parity == "odd" else (2097152, 2097152)
        endpoints = []
        for d, low, hexadecimal in rows:
            assert (d+shift//15) % 4 == 0 and (d+low) % 15 == 0
            r = (d+shift//15)//4
            for e in (low, low+15*(int(hexadecimal, 16).bit_length()-1)):
                u = (d+e)//15
                endpoints.append([r, u, e])
                bound = max(bound, abs(12*r*r-27*r*u+18*u*u-constant))
        arithmetic = {"Q_constant_A": constant, "absolute_Q_interval_bound": bound,
                      "trial_factor_limit": isqrt(bound),
                      **{name+"_range": [min(row[i] for row in endpoints), max(row[i] for row in endpoints)]
                         for i, name in enumerate(("r", "u", "e"))}}
        batch = {"length": 7, "parity": parity, "baseline": list(baseline),
                 "increments": increments, "free_bits": len(increments),
                 "all_word_assignments": 1 << len(increments), "H": h, "linear_shift": shift,
                 "raw_nonpositive_band": raw_band, "band": band, "complete": True,
                 "conditioned_original_bits": fixed_ids, "partitions": partitions,
                 "rows": rows, "support_size": size, "union_packed_bytes": union_peak,
                 "peak_partition_frontier_bytes": max(row["peak_packed_frontier_bytes"] for row in partitions),
                 "packed_payload_cap_bytes": CAP, "failed_and_comparison_routes": failures,
                 "arithmetic_bounds": arithmetic, **word_counts(baseline, increments, band)}
        batches.append(batch)
        print(json.dumps({"parity": parity, "forms": size,
                          "partition_peak": batch["peak_partition_frontier_bytes"],
                          "union_bytes": union_peak, "word_multiplicity": batch["word_multiplicity"],
                          "arithmetic_bounds": arithmetic}), flush=True)
    sources = [CHECKPOINT, "scripts/certify_suffix_seven_support.py", "lychrelf/suffix_lattice_support.py",
               "tests/test_suffix_lattice_support.py", "docs/suffix-seven-support.md",
               "scripts/certify_dyadic_four_suffixes.py", "scripts/certify_dyadic_suffix_nondegeneracy.py",
               "docs/suffix-primitive-conics.md", "results/suffix_primitive_conics_validation.json"]
    report = {"status": "complete_seven_edge_affine_band_support_certified",
              "checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
              "row_schema": ["d", "minimum_e", "support_bits_hex"],
              "row_interpretation": "Bit j denotes exactly (d, minimum_e+15*j).",
              "partition_interpretation": "Conditioned bit assignments are disjoint; their affine supports can overlap and are unioned with OR.",
              "batches": batches, "individual_form_multiplicities_saved": False,
              "totals": {"support_size": sum(row["support_size"] for row in batches),
                         "word_multiplicity": sum(row["word_multiplicity"] for row in batches),
                         "all_word_assignments": sum(row["all_word_assignments"] for row in batches)},
              "resource_scope": "Each producer frontier and each canonical output union separately obeys 32 MiB of packed bits. Dictionaries, old/new simultaneous frontiers, current expanded row, saved output, JSON text, and process overhead are additional memory; no process-memory bound is claimed.",
              "scope": "Complete support and exact d-column word counts for both seven-edge nonpositive norm bands. Arithmetic integer-center reduction and digit feasibility are not decided.",
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}}
    (ROOT/OUTPUT).write_bytes(gzip.compress((json.dumps(report, separators=(",", ":"))+"\n").encode(), mtime=0))
    print(json.dumps({"status": report["status"], "totals": report["totals"]}))


if __name__ == "__main__":
    main()
