"""Save exact controls for the valuation stopping-time and matrix jump theorem."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.dyadic_chain_acceleration import (
    base_residue, chain_state, hierarchy_coefficients, max_loop_repetitions,
    terminal_state, exit_edges,
)


def main():
    domains = []
    for n in range(129):
        residue, modulus = base_residue(n)
        domains.append({"repetitions": n, "coefficients": list(hierarchy_coefficients(n)),
                        "residue": residue, "modulus": modulus, "minimum_base": residue})
    histogram, digest = Counter(), sha256()
    for base in range(2, 65537, 16):
        row = terminal_state(base)
        histogram[row["maximum_loop_repetitions"]] += 1
        digest.update((json.dumps(row, sort_keys=True, separators=(",", ":"))+"\n").encode())
    jumps = []
    for n in (0, 1, 2, 8, 64, 256, 1024):
        residue, modulus = base_residue(n)
        for base in (residue, residue+modulus):
            jumps.append({"repetitions": n, "base": base,
                          "state": list(chain_state(base, n)),
                          "maximum_repetitions": max_loop_repetitions(base),
                          "terminal": terminal_state(base)})
    exit_inputs = {(n, base_residue(n)[0]+j*base_residue(n)[1])
                   for n in range(17) for j in range(8)}
    exit_inputs.update((row["repetitions"], row["base"]) for row in jumps)
    exits = [{"base": base, "repetitions": n, "edges": exit_edges(base, n)}
             for n, base in sorted(exit_inputs)]
    sources = (
        "lychrelf/dyadic_chain_acceleration.py", "scripts/certify_dyadic_chain_acceleration.py",
        "docs/dyadic-chain-acceleration.md", "results/dyadic_hierarchy.json",
        "results/dyadic_hierarchy_validation.json", "results/dyadic_hierarchy_review.json",
        "docs/dyadic-exits.md", "results/dyadic_exits_validation.json",
    )
    report = {
        "status": "exact_dyadic_chain_stopping_and_jump_certificate",
        "carry_loop": "00001100", "boundary_prefix": ["10001110", "00001100"],
        "exact_domain": "b>=2 and f(b)=0 mod2^(2*n+4), where f=8*b^2+29*b+38",
        "exact_maximum_repetitions": "floor((v2(f(b))-4)/2) for b=2 mod16; boundary unavailable otherwise",
        "norm_identity": "Q(z_n)=f(b)/120",
        "real_bounds": ["-1<p_n<b-1", "0<=t_n<b", "0<=p_n+p_(n+1)<b-1"],
        "domain_controls": domains,
        "numeric_controls": {"base_range": [2, 65536], "base_progression": [2, 16],
                             "bases": sum(histogram.values()),
                             "maximum_repetition_histogram": dict(sorted(histogram.items())),
                             "terminal_rows_digest": digest.hexdigest()},
        "large_jump_controls": jumps,
        "all_exit_controls": exits,
        "all_index_direct_centers": {
            "odd_centers": [], "even_centers": [{"base": 2, "repetitions": 0,
                                                  "core_digits": [0, 0, 0, 1]}],
            "necessary_norm_equation": "8*b^2+29*b+38=32*k^2",
            "complete_positive_factor_pairs": [[1, 375], [3, 125], [5, 75], [15, 25]],
            "only_integer_base_at_least_two": 2,
        },
        "examples": [terminal_state(b) for b in (2, 18, 130, 386, 1410, 52866, 4073906)],
        "conditional_density": {"survival_at_least_n": "4^(-n)",
                                "exactly_n": "3/4^(n+1)", "limiting_mean": "1/3"},
        "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
        "scope": "Exact repetition and all first exits of one fixed reachable carry chain, at every integer base and index. Subsequent paths, accepting cores, and ordinary Lychrel constructions are outside this theorem. Product count is logarithmic in the repetition index; integer bit cost is not claimed logarithmic.",
    }
    (ROOT/"results/dyadic_chain_acceleration.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "domains": len(domains),
                      "numeric_bases": sum(histogram.values()), "jump_controls": len(jumps),
                      "all_exit_states": len(exits)}))


if __name__ == "__main__":
    main()
