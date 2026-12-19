"""Produce all-width short-wait padding certificates with dead-leaf pruning."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_short_padding import TemporalGraph

SOURCES = ("lychrelf/binary_short_padding.py", "scripts/certify_binary_short_padding.py",
           "scripts/validate_binary_short_padding.py", "tests/test_binary_short_padding.py",
           "docs/binary-short-wait-padding.md", "lychrelf/binary_completed_returns.py",
           "results/lattice_checkpoint_verification.json")


def main():
    rows = []
    for gap in range(4):
        row = TemporalGraph(gap).certificate()
        rows.append(row)
        print(json.dumps({k: v for k, v in row.items() if k not in ("states", "successors", "root_indices")}), flush=True)
    data = {"schema": "binary-short-padding-v1", "gaps": rows,
            "all_width_padding_for_gaps": [0, 1, 2, 3], "arbitrary_gap_padding_asserted": False,
            "source_hashes": {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in SOURCES}}
    payload = (json.dumps(data, separators=(",", ":")) + "\n").encode()
    (ROOT / "results/binary_short_padding_certificate.json.gz").write_bytes(gzip.compress(payload, mtime=0))


if __name__ == "__main__":
    main()
