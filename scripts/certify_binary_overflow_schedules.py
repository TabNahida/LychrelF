#!/usr/bin/env python3
"""Certify exclusion of nonalternating overflow schedules of least period <=18."""

import gzip
import hashlib
import json
from collections import defaultdict
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.binary_overflow_schedule import primitive_schedules, schedule_lifts


def main():
    certificates = []
    for word in primitive_schedules(18):
        certificate = schedule_lifts(word, maximum_width=40, candidate_cap=100000,
                                     time_cap_seconds=30)
        assert certificate["status"] == "empty_recurrent_core", word
        certificates.append(certificate)
    control = schedule_lifts((0, 1), maximum_width=8, candidate_cap=100000,
                             time_cap_seconds=30)
    assert control["status"] == "width_cap"
    sources = ("lychrelf/binary_overflow_schedule.py", "lychrelf/exterior_block_lift.py",
               "scripts/certify_binary_overflow_schedules.py")
    source_hashes = {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}
    payload = {"schema": 1, "maximum_primitive_period": 18,
               "theorem": "No eventually periodic nonalternating binary overflow word has least period at most 18.",
               "source_sha256": source_hashes, "schedules": certificates,
               "alternating_control": control}
    path = ROOT/"results/binary_overflow_schedules.json.gz"
    encoded = json.dumps(payload, separators=(",", ":")).encode()
    path.write_bytes(gzip.compress(encoded, compresslevel=9, mtime=0))
    groups = defaultdict(lambda: {"schedules": 0, "candidate_states": 0, "candidate_edges": 0,
                                  "layers": 0, "maximum_empty_width": 0})
    for record in certificates:
        group = groups[record["schedule_period"]]
        group["schedules"] += 1
        group["layers"] += len(record["layers"])
        group["candidate_states"] += sum(len(layer["states"]) for layer in record["layers"])
        group["candidate_edges"] += sum(len(layer["edges"]) for layer in record["layers"])
        group["maximum_empty_width"] = max(group["maximum_empty_width"], record["layers"][-1]["width"])
    summary = {"certificate": str(path.relative_to(ROOT)),
               "certificate_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
               "source_sha256": source_hashes,
               "maximum_primitive_period": 18,
               "schedules": len(certificates),
               "per_period": {str(period): group for period, group in sorted(groups.items())},
               "alternating_control_retained_counts": [len(layer["retained_indices"])
                                                        for layer in control["layers"]],
               "candidate_states": sum(group["candidate_states"] for group in groups.values()),
               "candidate_edges": sum(group["candidate_edges"] for group in groups.values()),
               "certificate_bytes": path.stat().st_size}
    (ROOT/"results/binary_overflow_schedule_summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
