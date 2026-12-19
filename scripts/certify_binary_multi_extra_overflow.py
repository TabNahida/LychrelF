#!/usr/bin/env python3
"""Certify complete pulse languages with arbitrary positive A-gap lengths."""

import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.binary_pulse_language import finite_word_witness, pulse_language_lifts
from scripts.validate_binary_multi_extra_overflow import verify_payload


def produce_payload():
    first_word = (1, 1)*2+(0, 1)*4
    second_word = (1, 1)+(0, 1)
    first = finite_word_witness(7, (2, 111), (6, 98), first_word)
    second = finite_word_witness(7, (6, 98), (2, 111), second_word)
    return {
        "schema": 1,
        "proof": "docs/binary-multiple-extra-overflows.md",
        "isolated_pulses": pulse_language_lifts((1,), maximum_width=7),
        "double_pulse_clusters": pulse_language_lifts((2,), maximum_width=7),
        "alternating_positive_control": pulse_language_lifts((0,), maximum_width=7),
        "mixed_language_counterexample": {
            "width": 7, "first_macro": "D^2 A^4", "second_macro": "D A",
            "first_word": first_word, "second_word": second_word,
            "steps": first+second,
            "scope": "A formal width-seven local cycle only; not an actual infinite trajectory."},
    }


def main():
    payload = produce_payload()
    sources = ("lychrelf/binary_pulse_language.py",
               "scripts/certify_binary_multi_extra_overflow.py",
               "scripts/validate_binary_multi_extra_overflow.py",
               "lychrelf/exterior_block_lift.py", "lychrelf/binary_overflow_schedule.py")
    payload["source_sha256"] = {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
                                for name in sources}
    validation = verify_payload(payload)
    output = ROOT/"results/binary_multi_extra_overflow.json.gz"
    output.write_bytes(gzip.compress(json.dumps(payload, separators=(",", ":")).encode(),
                                     compresslevel=9, mtime=0))
    summary = {"certificate": str(output.relative_to(ROOT)),
               "certificate_sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
               "source_sha256": payload["source_sha256"], "certificate_bytes": output.stat().st_size,
               "validation": validation}
    (ROOT/"results/binary_multi_extra_overflow_summary.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
