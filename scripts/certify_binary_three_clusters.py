"""Produce the arbitrary-gap three-cluster normal-form certificate."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.binary_mixed_pulses import bounded_mixed_lifts
from lychrelf.binary_three_cluster_lift import bounded_three_cluster_lifts
from scripts.validate_binary_three_clusters import verify_payload


def main():
    payload = {
        "schema": 1,
        "theorem": "Every infinite binary trajectory with eventual cluster order (1,1,2) has eventual singleton gaps exactly one and double gaps at least four, with the certified exterior prefixes.",
        "proof_document": "docs/binary-three-cluster-normal-form.md",
        "unrestricted_macro_prefix": bounded_mixed_lifts(((1,), (1,), (2,)), maximum_width=15),
        "unrestricted_product_prefix": bounded_three_cluster_lifts(maximum_width=15),
        "normalized_product_control": bounded_three_cluster_lifts(
            maximum_width=15, singleton_gaps="one", minimum_double_gap=4),
        "scope": "The complete finite layers prove necessary conditions for unbounded gap sequences. Their nonempty recurrent sets do not prove an infinite trajectory or exclude the entire language.",
    }
    sources = ("lychrelf/binary_three_cluster_lift.py", "lychrelf/binary_mixed_pulses.py",
               "lychrelf/exterior_block_lift.py", "lychrelf/binary_overflow_schedule.py",
               "scripts/certify_binary_three_clusters.py", "scripts/validate_binary_three_clusters.py",
               "scripts/validate_binary_mixed_pulses.py", "docs/binary-three-cluster-normal-form.md")
    payload["source_sha256"] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}
    result = verify_payload(payload)
    path = ROOT/"results/binary_three_cluster_certificate.json.gz"
    path.write_bytes(gzip.compress(json.dumps(payload, separators=(",", ":")).encode(), mtime=0))
    summary = {"certificate": str(path.relative_to(ROOT)), "certificate_sha256": sha256(path.read_bytes()).hexdigest(),
               "source_sha256": payload["source_sha256"], "certificate_bytes": path.stat().st_size,
               "validation": result}
    (ROOT/"results/binary_three_cluster_summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "certificate_bytes": path.stat().st_size,
                      "product_totals": result["product_totals"]}, indent=2))


if __name__ == "__main__":
    main()
