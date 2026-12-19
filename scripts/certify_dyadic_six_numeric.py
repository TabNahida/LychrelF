"""Close the positive-leading six-edge branch by complete digit enumeration."""

from hashlib import sha256
import gzip
import json
from pathlib import Path

import certify_dyadic_four_suffixes as old

ROOT = Path(__file__).resolve().parents[1]
SUPPORT = "results/suffix_six_support.json.gz"
OUTPUT = "results/dyadic_six_numeric.json.gz"


def main():
    support = json.loads(gzip.decompress((ROOT/SUPPORT).read_bytes()))
    bounds = {row["parity"]: row["exact_extrema_norm_bounds"]["maximum_base"]
              for row in support["batches"]}
    assert bounds == {"odd": 96963, "even": 14529}
    limits = [[b, old.max_loop_repetitions(b)] for b in range(2, max(bounds.values())+1, 16)]
    pairs = sorted((n, b) for b, maximum in limits for n in range(maximum+1))
    numeric = [old.numeric_frontier(6, n, b) for n, b in pairs]
    assert all(layer["states"] == layer["edges"] for row in numeric for layer in row["layers"])
    accepted = [case for row in numeric for case in row["accepted"]]
    summaries = []
    for case in accepted:
        word = tuple(tuple(map(int, text)) for text in case["suffix"])
        form = old.center_numerator(word, case["parity"])
        leading = old.norm_polynomial(form)[0]
        summaries.append({"n": case["n"], "base": case["base"], "parity": case["parity"],
                          "width": case["integer_witness"]["width"],
                          "value": case["integer_witness"]["value"],
                          "form": list(form), "norm_leading_coefficient": leading})
    assert [(r["n"], r["base"], r["parity"], r["value"]) for r in summaries] == [
        (0, 2, "odd", "2225"), (0, 2, "even", "1201"), (0, 2, "odd", "2705"),
        (1, 2, "odd", "8561"), (1, 2, "even", "4465"), (1, 2, "odd", "9521"),
        (1, 2, "even", "5041"),
        (1, 52866, "even", "930569594377684850126154726889187564024701667122234060803319776243282063545")]
    sources = [SUPPORT, "results/suffix_six_support_validation.json",
               "results/extension_checkpoint_verification.json", "docs/dyadic-six-numeric.md",
               "scripts/certify_dyadic_six_numeric.py", "scripts/certify_dyadic_four_suffixes.py",
               "scripts/certify_dyadic_suffix_nondegeneracy.py", "scripts/certify_dyadic_short_suffixes.py",
               "lychrelf/dyadic_chain_acceleration.py", "docs/dyadic-chain-acceleration.md",
               "results/dyadic_five_suffixes.json.gz"]
    report = {"status": "positive_norm_six_edge_numeric_branch_certified",
              "suffix_length": 6, "positive_norm_base_bounds": bounds,
              "numeric_base_maximum": max(bounds.values()), "base_chain_limits": limits,
              "numeric_frontiers": numeric, "acceptance_summaries": summaries,
              "counts": {"numeric_pairs": len(pairs), "layers": sum(len(r["layers"]) for r in numeric),
                         "states": sum(x["states"] for r in numeric for x in r["layers"]),
                         "maximum_encountered_index": max(n for n, _ in pairs),
                         "positive_norm_acceptances": sum(r["norm_leading_coefficient"] > 0 for r in summaries),
                         "bounded_domain_acceptances": len(summaries), "merged_histories": 0},
              "positive_norm_branch_complete": True, "all_six_edge_forms_classified": False,
              "scope": "Complete positive-leading norm branch at six edges, plus a complete bounded numeric audit up to base 96963. The nonpositive branch at unbounded bases remains separate.",
              "sources_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}}
    (ROOT/OUTPUT).write_bytes(gzip.compress((json.dumps(report, separators=(",", ":"))+"\n").encode(), mtime=0))
    print(json.dumps({"status": report["status"], **report["counts"]}))


if __name__ == "__main__":
    main()
