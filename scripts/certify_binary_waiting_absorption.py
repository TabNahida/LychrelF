"""Produce a complete small carry graph for universal waiting absorption."""
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_waiting_absorption import build_certificate

BOUND_FILES = (
    "lychrelf/binary_waiting_absorption.py", "scripts/certify_binary_waiting_absorption.py",
    "scripts/validate_binary_waiting_absorption.py", "tests/test_binary_waiting_absorption.py",
    "docs/binary-waiting-absorption.md", "results/language_checkpoint_verification.json",
    "lychrelf/binary_short_padding.py", "lychrelf/binary_variable_returns.py",
    "lychrelf/binary_waiting_loops.py", "docs/binary-waiting-loops.md",
    "results/binary_waiting_loops_certificate.json", "results/binary_waiting_loops_validation.json",
    "docs/binary-backward-padding.md", "results/binary_backward_padding_certificate.json.gz",
    "results/binary_backward_padding_validation.json",
)


def main():
    certificate = build_certificate()
    certificate["source_hashes"] = {name: sha256((ROOT / name).read_bytes()).hexdigest() for name in BOUND_FILES}
    (ROOT / "results/binary_waiting_absorption_certificate.json").write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps({"states": len(certificate["states"]), "bad_roots": len(certificate["bad_roots"]),
                      "labelled_edges": sum(len(row["row"]) for row in certificate["states"])}))


if __name__ == "__main__":
    main()
