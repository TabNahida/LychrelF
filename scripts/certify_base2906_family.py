"""Turn the variable-base SMT discovery into an ordinary Lychrel family."""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/"scripts"))
sys.set_int_max_str_digits(0)

from certify_discovered_shell_families import certify
from certify_base1286_shell import portable_integers


def main():
    search = json.loads((ROOT/"results/base2906_core_search.json").read_text())
    assert len(search["rows"]) == 1
    row = search["rows"][0]
    assert row["base"] == 2906 and row["minimum_core_width_certified"]
    family = certify(row)
    assert family["core_width"] == 15 and family["outer_prefix_width"] == 1862
    assert family["seed_k_1"]["digit_count"] == 3740
    sources = ["scripts/certify_base2906_family.py", "scripts/certify_discovered_shell_families.py",
               "scripts/certify_extended_base_shells.py", "scripts/certify_base1286_shell.py",
               "scripts/probe_outer_bases.py", "results/base2906_core_search.json",
               "results/bounded_core_smt_initial_exploration.json"]
    result = {"status": "base2906_ordinary_lychrel_family_certified", "novelty_claimed": False,
              "proof_document": "docs/base2906-smt-family.md", "family": family,
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources},
              "scope": "Every integer shell parameter k >= 1. New to this repository, without a literature novelty claim.",
              "limits": "The shortest core is for this specific return equation. The 3740-digit seed is not claimed globally shortest. Decimal encoding does not assert base-ten Lychrel behavior."}
    (ROOT/"results/base2906_shell_family.json").write_text(json.dumps(portable_integers(result), indent=2)+"\n")
    print(json.dumps({"status": result["status"], "base": 2906, "core_width": 15,
                      "outer_prefix_width": 1862, "seed_digits": 3740,
                      "polynomial_minimum_k": family["polynomial_certificate"]["minimum_original_parameter"]}))


if __name__ == "__main__":
    main()
