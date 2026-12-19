"""Independently reconstruct all legal pairs, raw carry frontiers and witnesses."""

from hashlib import sha256
import gzip
import json
from pathlib import Path

import validate_dyadic_four_suffixes as raw

ROOT = Path(__file__).resolve().parents[1]
INPUT = "results/dyadic_six_numeric.json.gz"


def read(path):
    data = (ROOT/path).read_bytes()
    return json.loads(gzip.decompress(data) if path.endswith(".gz") else data)


def main():
    report = read(INPUT)
    assert report["status"] == "positive_norm_six_edge_numeric_branch_certified"
    for path, expected in report["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    support = read("results/suffix_six_support.json.gz")
    validated = read("results/suffix_six_support_validation.json")
    assert validated["status"] == "complete_six_edge_support_independently_verified"
    for path, expected in validated["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    bounds = {x["parity"]: x["exact_extrema_norm_bounds"]["maximum_base"] for x in support["batches"]}
    assert bounds == {x["parity"]: x["exact_extrema_norm_base_bound"] for x in validated["batches"]}
    assert report["positive_norm_base_bounds"] == bounds == {"odd": 96963, "even": 14529}
    assert report["numeric_base_maximum"] == max(bounds.values())
    limits = [[b, raw.chain_limit(b)] for b in range(2, max(bounds.values())+1, 16)]
    assert limits == report["base_chain_limits"]
    pairs = sorted((n, b) for b, maximum in limits for n in range(maximum+1))
    numeric = report["numeric_frontiers"]
    assert [(r["n"], r["base"]) for r in numeric] == pairs
    accepted = []
    for case in numeric:
        assert case["length"] == 6
        raw.numeric_frontier(case)
        assert all(layer["edges"] == layer["states"] for layer in case["layers"])
        for row in case["accepted"]:
            word = tuple(tuple(map(int, text)) for text in row["suffix"])
            form = raw.direct_form(word, row["parity"])
            leading = raw.norm_and_conic(form)[0][0]
            accepted.append({"n": row["n"], "base": row["base"], "parity": row["parity"],
                             "width": row["integer_witness"]["width"], "value": row["integer_witness"]["value"],
                             "form": list(form), "norm_leading_coefficient": leading})
    assert accepted == report["acceptance_summaries"]
    positive = [r for r in accepted if r["norm_leading_coefficient"] > 0]
    assert [(r["n"], r["base"], r["parity"], r["value"]) for r in positive] == [
        (0, 2, "odd", "2225"), (0, 2, "even", "1201"), (0, 2, "odd", "2705"), (1, 2, "even", "4465")]
    old = read("results/dyadic_five_suffixes.json.gz")
    old_cores = {(r["base"], r["integer_witness"]["width"], r["integer_witness"]["value"])
                 for r in old["accepted"]}
    duplicate = [r for r in accepted if (r["base"], r["width"], r["value"]) in old_cores]
    assert [r["value"] for r in duplicate] == ["2225", "1201", "2705"]
    counts = {"numeric_pairs": len(numeric), "layers": sum(len(r["layers"]) for r in numeric),
              "states": sum(x["states"] for r in numeric for x in r["layers"]),
              "maximum_encountered_index": max(n for n, _ in pairs),
              "positive_norm_acceptances": len(positive), "bounded_domain_acceptances": len(accepted),
              "merged_histories": 0}
    assert counts == report["counts"] == {"numeric_pairs": 8083, "layers": 48498, "states": 194573,
          "maximum_encountered_index": 6, "positive_norm_acceptances": 4,
          "bounded_domain_acceptances": 8, "merged_histories": 0}
    assert report["positive_norm_branch_complete"] is True and report["all_six_edge_forms_classified"] is False
    paths = [INPUT, "scripts/validate_dyadic_six_numeric.py", "scripts/validate_dyadic_four_suffixes.py",
             *report["sources_sha256"]]
    result = {"status": "positive_norm_six_edge_branch_independently_verified", **counts,
              "duplicate_five_edge_cores": len(duplicate),
              "imports_new_producer": False, "all_six_edge_forms_classified": False,
              "sources_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in dict.fromkeys(paths)}}
    (ROOT/"results/dyadic_six_numeric_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k: v for k, v in result.items() if k != "sources_sha256"}))


if __name__ == "__main__":
    main()
