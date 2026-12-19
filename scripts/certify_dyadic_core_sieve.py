"""Complete symbolic core graphs for nine disjoint dyadic base classes.

Singleton domains are evaluated to constant numeric coordinates before
state merging. No finite-domain branch is discarded in these certificates.
"""

from collections import deque
from hashlib import sha256
import json
from pathlib import Path
from time import monotonic

from parametric_core_bases import Affine, Domain, odd_domain, starts
from parametric_core_recurrence import transitions

ROOT = Path(__file__).resolve().parents[1]
PROFILES = ((10, 32), (14, 32), (22, 64), (38, 64), (26, 128),
            (30, 256), (70, 256), (194, 256), (218, 256))


def canonical(state, domain):
    """Replace affine expressions by their values only on a singleton."""
    if domain.lower == domain.upper:
        return (Affine(0, state[0].value(domain.lower)),
                Affine(0, state[1].value(domain.lower)), *state[2:])
    return state


def construct(residue, modulus, *, state_threshold=2000, seconds=10):
    if (type(residue) is not int or type(modulus) is not int or modulus < 4
            or modulus & (modulus-1) or not 2 <= residue < modulus or residue % 4 != 2):
        raise ValueError("a positive two-mod-four residue and dyadic modulus are required")
    if type(state_threshold) is not int or state_threshold < 4 or seconds <= 0:
        raise ValueError("positive time and at least four states are required")
    domain = Domain(residue, modulus, residue)
    keys = [(state, domain) for state in starts()]
    ids = {key: i for i, key in enumerate(keys)}
    pending = deque(range(4))
    rows, accepted, edges = [], set(), 0
    started = monotonic()
    cap = None
    while pending:
        if len(keys) >= state_threshold:
            cap = "state_threshold"; break
        if monotonic()-started >= seconds:
            cap = "seconds"; break
        index = pending.popleft()
        state, dom = keys[index]
        odd = odd_domain(state, dom)
        if odd is not None:
            assert odd.lower == odd.upper
            accepted.add(odd.lower)
        outgoing = []
        for target, td, _, high, even in transitions(state, dom):
            target = canonical(target, td)
            key = target, td
            if key not in ids:
                ids[key] = len(keys); keys.append(key); pending.append(ids[key])
            if even is not None:
                assert even.lower == even.upper
                accepted.add(even.lower)
            outgoing.append({"target": ids[key], "high_digit": high.record(),
                             "even_acceptance": even.record() if even else None})
        edges += len(outgoing)
        rows.append({"id": index, "state": [state[0].record(), state[1].record(), list(state[2:])],
                     "domain": dom.record(), "odd_acceptance": odd.record() if odd else None,
                     "edges": outgoing})
    return {"status": "complete_domain_graph" if cap is None else "cap_incomplete",
            "base_domain": domain.record(), "initial_states": [0, 1, 2, 3],
            "state_threshold": state_threshold, "seconds_limit": seconds,
            "cap": cap, "cap_semantics": "Threshold and time checked between atomic source expansions.",
            "state_count": len(keys), "expanded_sources": len(rows), "edge_count": edges,
            "pending_sources": list(pending), "accepted_bases": sorted(accepted), "states": rows}


def summarize(graph):
    return {k: v for k, v in graph.items() if k not in ("states", "pending_sources")} | {
        "pending_source_count": len(graph["pending_sources"]),
        "singleton_states": sum(r["domain"]["minimum_base"] == r["domain"]["maximum_base"]
                                for r in graph["states"])}


def main():
    graphs = [construct(*profile) for profile in PROFILES]
    assert all(g["status"] == "complete_domain_graph" for g in graphs)
    assert [g["accepted_bases"] for g in graphs] == [[], [], [], [], [26], [], [], [], []]
    rejected = sorted(r for r in range(2, 256, 4)
                      if any(r % m == a for a, m in PROFILES))
    assert len(rejected) == 30
    sources = ("scripts/certify_dyadic_core_sieve.py", "scripts/parametric_core_bases.py",
               "scripts/parametric_core_recurrence.py", "docs/dyadic-core-base-sieve.md")
    result = {"status": "complete_dyadic_sieve_with_base26_exception",
              "profiles": [list(p) for p in PROFILES], "graphs": graphs,
              "summary": [summarize(g) for g in graphs],
              "excluded_residues_mod256_except_base26": rejected,
              "remaining_residues_mod256": sorted(set(range(2, 256, 4))-set(rejected)),
              "positive_exception": {"base": 26, "digits_most_first": [6, 14, 7]},
              "upper_asymptotic_core_base_density": {"numerator": 17, "denominator": 192},
              "sources_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
              "scope": "All integer bases in the stated progressions and every core width for the specified four-half-step return. Remaining residue classes are not asserted to accept; no new ordinary Lychrel family is claimed."}
    (ROOT/"results/dyadic_core_sieve.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result["summary"], indent=2))


if __name__ == "__main__":
    main()
