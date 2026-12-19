"""Independently verify the combined six-edge classification and core list."""

from collections import Counter
from hashlib import sha256
import gzip
import json
from pathlib import Path

import validate_dyadic_four_suffixes as raw

ROOT = Path(__file__).resolve().parents[1]
INPUT = "results/dyadic_six_suffixes.json.gz"


def read(path):
    source = (ROOT/path).read_bytes()
    return json.loads(gzip.decompress(source) if path.endswith(".gz") else source)


def check_sources(report):
    for path, expected in report["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path


def main():
    report = read(INPUT)
    check_sources(report)
    assert report["status"] == "all_index_six_edge_suffix_classification_certified"
    assert report["suffix_length"] == 6 and report["all_six_edge_forms_classified"] is True
    assert report["hierarchy_index_cutoff"] is None and report["base_cutoff"] is None
    conic = read("results/suffix_six_conics.json.gz")
    cv = read("results/suffix_six_conics_validation.json")
    positive = read("results/dyadic_six_numeric.json.gz")
    pv = read("results/dyadic_six_numeric_validation.json")
    assert conic["status"] == "nonpositive_six_edge_conics_certified"
    assert cv["status"] == "nonpositive_six_edge_conics_independently_verified"
    assert positive["status"] == "positive_norm_six_edge_numeric_branch_certified"
    assert pv["status"] == "positive_norm_six_edge_branch_independently_verified"
    assert positive["positive_norm_branch_complete"] is True
    for prerequisite in (conic, cv, positive, pv):
        check_sources(prerequisite)
    assert cv["sources_sha256"]["results/suffix_six_conics.json.gz"] == sha256((ROOT/"results/suffix_six_conics.json.gz").read_bytes()).hexdigest()
    assert pv["sources_sha256"]["results/dyadic_six_numeric.json.gz"] == sha256((ROOT/"results/dyadic_six_numeric.json.gz").read_bytes()).hexdigest()
    assert conic["candidate_row_schema"] == ["parity", "d", "e", "n", "base"]
    assert conic["unresolved"] == []
    candidates = conic["candidate_forms"]
    pairs = sorted({(row[3], row[4]) for row in candidates})
    assert [list(pair) for pair in pairs] == conic["numeric_candidate_pairs"]
    assert len(candidates) == 2400 and len(pairs) == 739
    frontiers = report["numeric_conic_frontiers"]
    assert [(row["n"], row["base"]) for row in frontiers] == pairs
    for frontier in frontiers:
        assert frontier["length"] == 6
        assert 0 <= frontier["n"] <= raw.chain_limit(frontier["base"])
        raw.numeric_frontier(frontier)
        assert all(layer["states"] == layer["edges"] for layer in frontier["layers"])
    accepted = [case for row in frontiers for case in row["accepted"]]
    bounded = [case for row in positive["numeric_frontiers"] for case in row["accepted"]]
    assert accepted == bounded == report["accepted"]
    assert [(r["n"], r["base"], r["parity"], r["integer_witness"]["width"]) for r in accepted] == [
        (0, 2, "odd", 15), (0, 2, "even", 14), (0, 2, "odd", 15),
        (1, 2, "odd", 17), (1, 2, "even", 16), (1, 2, "odd", 17),
        (1, 2, "even", 16), (1, 52866, "even", 16)]
    sign_counts = Counter()
    for case in accepted:
        word = tuple(tuple(map(int, carry)) for carry in case["suffix"])
        form = raw.direct_form(word, case["parity"])
        leading = raw.norm_and_conic(form)[0][0]
        sign_counts["positive" if leading > 0 else "nonpositive"] += 1
        if leading <= 0:
            assert [case["parity"], form[2], form[3], case["n"], case["base"]] in candidates
    assert sign_counts == {"positive": 4, "nonpositive": 4}
    five = read("results/dyadic_five_suffixes.json.gz")
    fv = read("results/dyadic_five_suffixes_validation.json")
    four = read("results/dyadic_four_suffixes.json.gz")
    check_sources(five)
    check_sources(fv)
    check_sources(four)
    assert fv["status"] == "independent_all_index_five_edge_suffix_checks_passed"
    assert fv["distinct_binary_cores_through_five_edges"] == 8
    assert fv["distinct_nonbinary_cores_through_five_edges"] == 1
    raw.verify_short_prerequisite()
    short = read("results/dyadic_short_suffixes.json")["accepted"]
    earlier = five["accepted"]+four["new_accepted"]+short
    unique, old_keys = {}, set()
    for index, case in enumerate(earlier+accepted):
        witness = case["integer_witness"]
        n = case["n"] if "n" in case else case["repetitions"]
        raw.verify_witness(witness, n, case["suffix"], case["parity"])
        key = witness["base"], witness["width"], witness["value"]
        digits = witness["digits_most_first"]
        assert key not in unique or unique[key] == digits
        unique[key] = digits
        if index < len(earlier):
            old_keys.add(key)
    catalogue = [{"base": b, "width": w, "value": v, "digits_most_first": unique[b, w, v]}
                 for b, w, v in sorted(unique)]
    assert catalogue == report["distinct_cores_through_six_edges"]
    assert Counter(row["base"] for row in catalogue) == {2: 12, 27026: 1, 52866: 1}
    additions = [row for row in catalogue if (row["base"], row["width"], row["value"]) not in old_keys]
    assert additions == report["new_to_shorter_catalogue"] and len(additions) == 5
    assert [row["value"] for row in additions if row["base"] == 2] == ["4465", "5041", "8561", "9521"]
    positive_pairs = {(row["n"], row["base"]) for row in positive["numeric_frontiers"]}
    assert {(n, b) for n, b in pairs if b <= 96963} <= positive_pairs
    counts = {"conic_candidate_forms": len(candidates), "conic_numeric_pairs": len(pairs),
              "conic_numeric_layers": sum(len(row["layers"]) for row in frontiers),
              "conic_numeric_states": sum(layer["states"] for row in frontiers for layer in row["layers"]),
              "conic_pairs_above_positive_bound": sum(b > 96963 for _, b in pairs),
              "maximum_conic_candidate_base": max(b for _, b in pairs),
              "distinct_numeric_pairs_across_both_branches": len(positive_pairs | set(pairs)),
              "six_edge_acceptances": len(accepted), "merged_numeric_histories": 0,
              "distinct_binary_cores_through_six_edges": 12,
              "distinct_nonbinary_cores_through_six_edges": 2,
              "new_to_shorter_catalogue": len(additions)}
    assert counts == report["counts"]
    assert counts["conic_numeric_layers"] == 4434 and counts["conic_numeric_states"] == 18001
    assert counts["conic_pairs_above_positive_bound"] == 74
    assert counts["maximum_conic_candidate_base"] == 192066
    assert counts["distinct_numeric_pairs_across_both_branches"] == 8157
    paths = [INPUT, "scripts/validate_dyadic_six_suffixes.py", "scripts/validate_dyadic_four_suffixes.py",
             *report["sources_sha256"]]
    result = {"status": "all_index_six_edge_suffix_classification_independently_verified",
              **counts, "all_six_edge_forms_classified": True,
              "positive_branch_reused_from_source_bound_independent_validation": True,
              "every_conic_pair_reconstructed_from_original_digit_columns": True,
              "imports_new_producer": False,
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in dict.fromkeys(paths)}}
    (ROOT/"results/dyadic_six_suffixes_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({key: value for key, value in result.items() if key != "sources_sha256"}))


if __name__ == "__main__":
    main()
