#!/usr/bin/env python3
"""Certify arbitrarily spaced alternating singleton/double pulse exclusion."""

import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.binary_mixed_pulses import bounded_mixed_lifts
from scripts.validate_binary_mixed_pulses import verify_payload


def main():
    initial = bounded_mixed_lifts(maximum_width=40, caps={"pair_states": 20000})
    assert initial["status"] == "cap_incomplete" and initial["unexpanded_frontier"]["width"] == 19
    initial_summary = {key: value for key, value in initial.items() if key != "layers"}
    initial_summary["complete_layer_statistics"] = [{"width": row["width"], **row["statistics"]}
                                                      for row in initial["layers"]]
    del initial
    theorem = bounded_mixed_lifts(maximum_width=40)
    assert theorem["status"] == "empty_recurrent_core"
    payload = {"schema": 1,
               "theorem": "No infinite positive binary reverse-and-add trajectory eventually alternates singleton and double D clusters with arbitrary positive A gaps.",
               "proof_document": "docs/binary-mixed-pulse-languages.md",
               "alternating_clusters": theorem,
               "alternating_addition_control": bounded_mixed_lifts(((0,),), maximum_width=7),
               "unrestricted_union_control": bounded_mixed_lifts(((1, 2),), maximum_width=7),
               "initial_capped_probe": initial_summary}
    sources = ("lychrelf/binary_mixed_pulses.py", "scripts/certify_binary_mixed_pulses.py",
               "scripts/validate_binary_mixed_pulses.py", "lychrelf/exterior_block_lift.py",
               "lychrelf/binary_overflow_schedule.py")
    payload["source_sha256"] = {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}
    report = verify_payload(payload)
    path = ROOT/"results/binary_mixed_pulses.json.gz"
    path.write_bytes(gzip.compress(json.dumps(payload, separators=(",", ":")).encode(), compresslevel=9, mtime=0))
    summary = {"certificate": str(path.relative_to(ROOT)), "certificate_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
               "source_sha256": payload["source_sha256"], "certificate_bytes": path.stat().st_size,
               "validation": report}
    (ROOT/"results/binary_mixed_pulses_summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "certificate_bytes": path.stat().st_size,
                      "theorem_totals": report["theorem_totals"], "theorem_peaks": report["theorem_peaks"]}, indent=2))


if __name__ == "__main__":
    main()
