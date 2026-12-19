"""Bounded full-domain discovery scan; capped classes remain unclassified."""

from hashlib import sha256
import json
from pathlib import Path

from certify_dyadic_core_sieve import construct, summarize

ROOT = Path(__file__).resolve().parents[1]


def main():
    rows = []
    for modulus in (8, 16, 32, 64, 128, 256):
        for residue in range(2, modulus, 4):
            graph = construct(residue, modulus, state_threshold=2000, seconds=5)
            rows.append(summarize(graph))
    sources = ("scripts/probe_dyadic_core_sieve.py", "scripts/certify_dyadic_core_sieve.py",
               "scripts/parametric_core_bases.py", "scripts/parametric_core_recurrence.py",
               "results/dyadic_core_sieve_initial_exploration.json",
               "results/dyadic_core_sieve_initial_probe_source.txt")
    data = {"status": "bounded_full_domain_scan_with_explicit_per_class_status",
            "rows": rows, "moduli": [8, 16, 32, 64, 128, 256],
            "state_threshold_per_class": 2000, "seconds_per_class": 5,
            "sources_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
            "scope": "Finite singleton branches are fully retained. Observed acceptances and nonempty capped queues do not classify a capped progression. Complete theorem graphs are saved in a separate certificate."}
    (ROOT/"results/dyadic_core_sieve_exploration.json").write_text(json.dumps(data, indent=2)+"\n")
    print(json.dumps({"classes": len(rows),
                      "completed": sum(row["status"] == "complete_domain_graph" for row in rows),
                      "capped": sum(row["status"] == "cap_incomplete" for row in rows)}))


if __name__ == "__main__":
    main()
