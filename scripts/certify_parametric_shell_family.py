"""Turn the new width-bounded all-base discovery into a literal shell family."""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.set_int_max_str_digits(0)

from certify_discovered_shell_families import certify
from certify_base1286_shell import portable_integers
from probe_outer_bases import arithmetic_criterion


def main():
    source = "results/parametric_core_layers_width15.json"
    search = json.loads((ROOT/source).read_text())
    assert search["isolated_bases_and_minimum_widths"]["27026"] == 13
    record = min((r for r in search["accepting_paths"] if r["integer_witness"]["base"] == 27026),
                 key=lambda r: r["width"])
    row = {"base": 27026, "core": record["integer_witness"], "minimum_core_width_certified": True}
    family = certify(row)
    assert family["core_width"] == 13 and family["outer_prefix_width"] == 4497
    assert family["seed_k_1"]["digit_count"] == 9008
    rejected = arithmetic_criterion(51326)
    assert not rejected["outer_shell_exists"]
    sources = [source, "scripts/certify_parametric_shell_family.py", "scripts/certify_discovered_shell_families.py",
               "scripts/certify_extended_base_shells.py", "scripts/certify_base1286_shell.py",
               "scripts/probe_outer_bases.py"]
    result = {"status": "base27026_ordinary_lychrel_family_certified", "novelty_claimed": False,
              "proof_document": "docs/parametric-core-layers.md", "family": family,
              "other_new_core_base_outer_obstruction": rejected,
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
              "scope": "Every integer shell parameter k >= 1. Base51326 has a returning core but fails this outer-shell criterion.",
              "limits": "No literature novelty, globally shortest seed, or decimal Lychrel existence is claimed. Minimum core widths concern the specified return equation."}
    (ROOT/"results/parametric_discovered_shell_family.json").write_text(json.dumps(portable_integers(result), indent=2)+"\n")
    print(json.dumps({"base": 27026, "core_width": 13, "outer_width": 4497, "seed_digits": 9008,
                      "seed_decimal_digits": len(family["seed_k_1"]["decimal_value"]),
                      "polynomial_minimum_k": family["polynomial_certificate"]["minimum_original_parameter"]}))


if __name__ == "__main__":
    main()
