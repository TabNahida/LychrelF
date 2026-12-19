"""Independently validate all 4095 base-six period-twelve certificates.

The modular check uses direct integer gcd arithmetic. Graph validation
enumerates whole carry vectors independently of the graph generator.
No saved digest is treated as a proof of graph closure.
"""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path

from validate_one_run_periods import validate_graph

ROOT = Path(__file__).resolve().parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=ROOT/"results/one_run_period_twelve_certificates.json")
    parser.add_argument("--output", type=Path, default=ROOT/"results/one_run_period_twelve_validation.json")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    assert data["base"] == 6 and data["period"] == 12 and data["bulk_digits"] == [1, 2, 4, 3]*3
    expected = set(product((0, 1), repeat=12))-{(0,)*12}
    assert len(data["patterns"]) == len(expected) == 4095
    assert {tuple(row["input_overflow_pattern"]) for row in data["patterns"]} == expected
    counts = Counter()
    cache = {}
    for index, row in enumerate(data["patterns"]):
        pattern = tuple(row["input_overflow_pattern"])
        proof = row["certificate"]
        growth = sum(pattern)
        assert proof["base"] == 6 and proof["period"] == 12 and proof["parameter_growth"] == growth
        if row["proof_kind"] == "digit_sum_growth_congruence":
            assert proof["bulk_digit"] == 1 and proof["excluded"]
            divisor = gcd(2**12-1, 6-1)
            assert growth % divisor != 0
            assert proof["solvability_divisor"] == divisor == 5
            assert proof["required_growth_multiple"] == 5
            assert proof["solvability_remainder"] == growth % divisor
            counts["independent_modular_exclusions"] += 1
        else:
            assert row["proof_kind"] == "complete_forward_carry_graph"
            assert tuple(proof["input_overflow_pattern"]) == pattern
            assert proof["input_bulk_digits"] == data["bulk_digits"]
            rotation = proof["phase_rotation"]
            assert tuple(proof["overflow_pattern"]) == pattern[rotation:]+pattern[:rotation]
            assert proof["bulk_digits"] == data["bulk_digits"][rotation:]+data["bulk_digits"][:rotation]
            assert proof["graph_exhausted"]
            validate_graph(proof, cache, counts)
        if (index+1) % 256 == 0:
            print(json.dumps({"checked_patterns": index+1, "counts": dict(counts)}), flush=True)
    assert counts["independent_modular_exclusions"] == 3237
    assert counts["complete_negative_graphs_verified"] == 858
    result = {
        "status": "independent_base_six_period_twelve_certificate_audit_passed",
        "source": str(args.input.relative_to(ROOT)) if args.input.is_relative_to(ROOT) else str(args.input),
        "source_sha256": sha256(args.input.read_bytes()).hexdigest(),
        "all_4095_nonzero_patterns_verified": True,
        "distinct_exhaustive_integer_edge_enumerations": len(cache), **dict(counts),
        "proof_document": "docs/one-run-reverse-automaton.md",
        "scope": "All boundary widths for base six, period twelve, and its unique nonextreme bulk cycle.",
        "old_graph_digests_used_as_proofs": False}
    args.output.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
