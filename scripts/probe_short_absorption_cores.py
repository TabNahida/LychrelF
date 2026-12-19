"""Explore every reduced short absorption seed in selected compatible bases."""

from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.core_endpoints import endpoint_ladder
from short_absorption_core_dynamics import reduced_seed, trace_digit_core


def main():
    source = ROOT/"results/outer_base_arithmetic_bases2_20000.json"
    bases = [base for base in json.loads(source.read_text())["bases_with_outer_shells"] if base <= 2000]
    rows, counts = [], Counter()
    start = time.monotonic()
    for base in bases:
        for digit in endpoint_ladder(base):
            if digit % 2 == 0:
                continue
            seed = reduced_seed(base, digit)
            outcome = trace_digit_core(base, seed, max_steps=1024, max_width=2048, max_seconds=3)
            rows.append({"base": base, "last_digit": digit, "seed_digits_most_first": seed[::-1],
                         "max_steps": 1024, "max_width": 2048, "max_seconds": 3, **outcome})
            counts[outcome["status"]] += 1
    followups = []
    for base in (326, 950, 1010, 1106, 1286, 1502, 1538, 1634):
        outcome = trace_digit_core(base, [1, 2, 0], max_steps=8192, max_width=8192, max_seconds=10)
        followups.append({"base": base, "last_digit": 1, "seed_digits_most_first": [0, 2, 1],
                          "max_steps": 8192, "max_width": 8192, "max_seconds": 10, **outcome})
    result = {
        "status": "bounded_reduced_short_absorption_survey_completed",
        "proof_document": "docs/short-absorption-core-dynamics.md",
        "base_selection": "Every base at most 2000 in the saved exact outer-shell base catalogue.",
        "base_count": len(bases), "bases": bases,
        "outer_catalogue_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "scope": "Every even-base normalized cycle with an absorption phase of width four contains a Q_b(d) seed with odd d in the endpoint ladder. Termination excludes such a cycle; successful forward entry only identifies the reached cycle. Capped traces remain unresolved. This is not a search of all normalized cores.",
        "rows": rows, "counts": dict(counts), "targeted_followups": followups,
        "elapsed_seconds": time.monotonic()-start,
        "exploratory_history": {
            "initial_scan": "18123 second-image endpoint/checksum candidates at absorption endpoint q, widths two through four, outer-compatible bases 152 through 500; 18099 failures and 24 step-cap hits at 512 steps, no cycles.",
            "duplicate_discovery": "All 24 capped inputs mapped after one absorption to the same three-digit shape 021 in their own base.",
            "discarded_implementation": "A scalar follow-up hit Python's 4300-decimal-digit string-conversion limit while serializing a long path. This software exception was not a mathematical outcome. The durable tracer uses exact digit columns and byte equality and does not serialize large decimal integers.",
        },
    }
    with gzip.open(ROOT/"results/short_absorption_core_orbits.json.gz", "wt") as stream:
        json.dump(result, stream, separators=(",", ":"))
    summary = {key: value for key, value in result.items() if key not in ("rows", "targeted_followups")}
    summary["full_orbit_results"] = "results/short_absorption_core_orbits.json.gz"
    fields = ("base", "last_digit", "status", "steps_completed", "maximum_visited_width",
              "cycle_start", "primitive_core_period", "ordinary_period", "shell_gain",
              "cycle_digits_most_first", "elapsed_seconds")
    summary["rows"] = [{key: row[key] for key in fields if key in row} for row in rows]
    summary["targeted_followups"] = [{key: row[key] for key in fields if key in row} for row in followups]
    (ROOT/"results/short_absorption_core_orbits.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps({"counts": dict(counts), "base_count": len(bases), "seed_count": len(rows),
                      "followups": summary["targeted_followups"], "elapsed_seconds": result["elapsed_seconds"]}))


if __name__ == "__main__":
    main()
