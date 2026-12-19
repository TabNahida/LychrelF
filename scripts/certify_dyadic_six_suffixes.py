"""Combine complete six-edge norm branches and reconstruct all conic pairs."""

from collections import Counter
from hashlib import sha256
import gzip
import json
from pathlib import Path

import certify_dyadic_four_suffixes as numeric

ROOT = Path(__file__).resolve().parents[1]
CONIC = "results/suffix_six_conics.json.gz"
CONIC_VALIDATION = "results/suffix_six_conics_validation.json"
POSITIVE = "results/dyadic_six_numeric.json.gz"
POSITIVE_VALIDATION = "results/dyadic_six_numeric_validation.json"
OUTPUT = "results/dyadic_six_suffixes.json.gz"


def read(path):
    source = (ROOT/path).read_bytes()
    return json.loads(gzip.decompress(source) if path.endswith(".gz") else source)


def core_catalogue(cases):
    unique = {}
    for row in cases:
        witness = row["integer_witness"]
        key = witness["base"], witness["width"], witness["value"]
        digits = witness["digits_most_first"]
        assert key not in unique or unique[key] == digits
        unique[key] = digits
    return [{"base": base, "width": width, "value": value,
             "digits_most_first": unique[base, width, value]}
            for base, width, value in sorted(unique)]


def main():
    conic, conic_validation = read(CONIC), read(CONIC_VALIDATION)
    positive, positive_validation = read(POSITIVE), read(POSITIVE_VALIDATION)
    assert conic["status"] == "nonpositive_six_edge_conics_certified"
    assert conic_validation["status"] == "nonpositive_six_edge_conics_independently_verified"
    assert positive_validation["status"] == "positive_norm_six_edge_branch_independently_verified"
    for report in (conic, conic_validation, positive, positive_validation):
        for path, expected in report["sources_sha256"].items():
            assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    assert conic["candidate_row_schema"] == ["parity", "d", "e", "n", "base"]
    assert conic["unresolved"] == []
    candidates = conic["candidate_forms"]
    pairs = sorted({(row[3], row[4]) for row in candidates})
    assert [list(pair) for pair in pairs] == conic["numeric_candidate_pairs"]
    assert len(candidates) == 2400 and len(pairs) == 739
    frontiers = [numeric.numeric_frontier(6, n, base) for n, base in pairs]
    assert all(layer["edges"] == layer["states"] for row in frontiers for layer in row["layers"])
    accepted = [case for row in frontiers for case in row["accepted"]]
    assert accepted == [case for row in positive["numeric_frontiers"] for case in row["accepted"]]
    for case in accepted:
        suffix = tuple(tuple(map(int, carry)) for carry in case["suffix"])
        a, c, d, e = numeric.center_numerator(suffix, case["parity"])
        if numeric.norm_polynomial((a, c, d, e))[0] <= 0:
            assert [case["parity"], d, e, case["n"], case["base"]] in candidates
    previous = read("results/dyadic_five_suffixes.json.gz")["accepted"]
    previous += read("results/dyadic_four_suffixes.json.gz")["new_accepted"]
    previous += read("results/dyadic_short_suffixes.json")["accepted"]
    catalogue = core_catalogue(previous+accepted)
    assert Counter(row["base"] for row in catalogue) == {2: 12, 27026: 1, 52866: 1}
    old_keys = {(row["base"], row["width"], row["value"]) for row in core_catalogue(previous)}
    additions = [row for row in catalogue if (row["base"], row["width"], row["value"]) not in old_keys]
    positive_pairs = {(row["n"], row["base"]) for row in positive["numeric_frontiers"]}
    counts = {"conic_candidate_forms": len(candidates), "conic_numeric_pairs": len(pairs),
              "conic_numeric_layers": sum(len(row["layers"]) for row in frontiers),
              "conic_numeric_states": sum(layer["states"] for row in frontiers for layer in row["layers"]),
              "conic_pairs_above_positive_bound": sum(base > 96963 for _, base in pairs),
              "maximum_conic_candidate_base": max(base for _, base in pairs),
              "distinct_numeric_pairs_across_both_branches": len(positive_pairs | set(pairs)),
              "six_edge_acceptances": len(accepted), "merged_numeric_histories": 0,
              "distinct_binary_cores_through_six_edges": 12,
              "distinct_nonbinary_cores_through_six_edges": 2,
              "new_to_shorter_catalogue": len(additions)}
    assert counts["conic_numeric_layers"] == 4434 and counts["conic_numeric_states"] == 18001
    assert counts["conic_pairs_above_positive_bound"] == 74
    assert counts["maximum_conic_candidate_base"] == 192066
    assert counts["distinct_numeric_pairs_across_both_branches"] == 8157
    assert counts["six_edge_acceptances"] == 8 and len(additions) == 5
    paths = [CONIC, CONIC_VALIDATION, POSITIVE, POSITIVE_VALIDATION,
             "docs/dyadic-six-suffixes.md", "scripts/certify_dyadic_six_suffixes.py",
             "scripts/certify_dyadic_four_suffixes.py", "scripts/certify_dyadic_short_suffixes.py",
             "results/dyadic_five_suffixes.json.gz", "results/dyadic_five_suffixes_validation.json",
             "results/dyadic_four_suffixes.json.gz", "results/dyadic_short_suffixes.json"]
    report = {"status": "all_index_six_edge_suffix_classification_certified",
              "scope": "Complete six-edge classification for the specified dyadic boundary and permitted first edge, over every base and every legal hierarchy index. Fixed-width cores are not ordinary seeds.",
              "suffix_length": 6, "hierarchy_index_cutoff": None, "base_cutoff": None,
              "all_six_edge_forms_classified": True,
              "numeric_conic_frontiers": frontiers, "accepted": accepted,
              "distinct_cores_through_six_edges": catalogue,
              "new_to_shorter_catalogue": additions, "counts": counts,
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in paths}}
    (ROOT/OUTPUT).write_bytes(gzip.compress((json.dumps(report, separators=(",", ":"))+"\n").encode(), mtime=0))
    print(json.dumps({"status": report["status"], **counts}))


if __name__ == "__main__":
    main()
