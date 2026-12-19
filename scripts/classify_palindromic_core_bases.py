"""Classify bases with a palindromic exact core through a fixed odd width.

Palindromic cores are irreducible under both universal block lifts and
ordinary shell padding. Their last two carries must swap at every edge,
reducing the symbolic branch alphabet from 256 to 64 choices. The base
remains unrestricted. See docs/irreducible-palindromic-core-bases.md.
"""

import argparse
from itertools import product
import json
from pathlib import Path
import time

from parametric_core_bases import Domain, check_word, odd_domain, starts
from probe_core_carry_pumping import contains, fixed_edge, state_record


def covered(domain, accepted):
    if domain.upper is None:
        return False
    count = (domain.upper - domain.lower) // domain.modulus + 1
    return count <= len(accepted) and all(base in accepted for base in
                                          range(domain.lower, domain.upper + 1, domain.modulus))


def classify(max_width):
    # The zero state generates precisely maximum/zero padding, which
    # cannot be palindromic because its first and last digits differ.
    frontier = {(state, Domain()): (state,) for state in starts()[1:]}
    accepted, layers = {}, []
    bits = list(product((0, 1), repeat=6))
    begun = time.monotonic()
    for depth in range((max_width + 1) // 2):
        width = 2 * depth + 1
        accepted_here = []
        for (state, domain), path in frontier.items():
            accepting = odd_domain(state, domain)
            if accepting is None:
                continue
            base = accepting.lower
            assert base == accepting.upper
            if base in accepted:
                continue
            low = [item[0].value(base) for item in path]
            word = low[:-1] + low[::-1]
            assert word == word[::-1] and len(word) == width
            accepted[base] = {
                "base": base, "minimum_palindromic_core_width": width,
                "witness": check_word(base, word),
                "symbolic_state_path": [state_record(item) for item in path],
                "accepting_base_domain": accepting.record(),
            }
            accepted_here.append(base)
        following = {}
        edges = pruned = 0
        if width + 2 <= max_width:
            for (state, domain), path in frontier.items():
                if covered(domain, accepted):
                    pruned += 1
                    continue
                last_carries = (state[-1], state[-2])
                for leading_bits in bits:
                    edge, _ = fixed_edge(state, domain, leading_bits + last_carries)
                    if edge is None:
                        continue
                    target, new_domain, low, high, even = edge
                    assert high == state[0] and even is None
                    edges += 1
                    following.setdefault((target, new_domain), path + (target,))
        layer = {"folded_depth": depth, "core_width": width,
                 "symbolic_states": len(frontier), "new_accepting_bases": sorted(accepted_here),
                 "covered_finite_domains_pruned": pruned, "legal_symbolic_edges": edges,
                 "next_symbolic_states": len(following)}
        layers.append(layer)
        print(json.dumps(layer), flush=True)
        frontier = following
    return {"status": "exact_all_base_palindromic_core_classification_at_bounded_width",
            "proof_document": "docs/irreducible-palindromic-core-bases.md",
            "maximum_core_width": max_width, "base_cutoff": None,
            "even_width_exclusion": "A palindromic folded edge swaps unequal h carries; even acceptance requires them equal.",
            "universal_lift_irreducibility": "Every nontrivial lifted word has 0 immediately after its outer source prefix and b-1 immediately before its source suffix.",
            "finite_domain_pruning": "A domain containing only bases already witnessed at this or a smaller width is unnecessary for existential base classification.",
            "layers": layers, "accepting_bases": sorted(accepted),
            "witnesses": [accepted[base] for base in sorted(accepted)],
            "elapsed_seconds": round(time.monotonic() - begun, 6),
            "scope": "Exact only for palindromic cores through the stated width; not an all-width or all-core classification.",
            "new_lychrel_base_claimed": False, "novelty_claimed": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-width", type=int, default=21)
    parser.add_argument("--output", type=Path, default=Path("results/palindromic_core_bases_width21.json"))
    args = parser.parse_args()
    if args.max_width < 1:
        parser.error("maximum width must be positive")
    report = classify(args.max_width)
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"accepting_bases": report["accepting_bases"],
                      "maximum_core_width": args.max_width, "base_cutoff": None}))


if __name__ == "__main__":
    main()
