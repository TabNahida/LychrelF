"""Preserve the three exploratory symbolic domains preceding the certificate.

The adjacent progression is deliberately capped. A complete source is
expanded atomically, so the recorded state total can cross the threshold.
Only exhausted queues establish complete domain graphs.
"""

from collections import deque
from hashlib import sha256
import json
from pathlib import Path

from parametric_core_bases import Domain, odd_domain, starts, transitions

ROOT = Path(__file__).resolve().parents[1]


def probe(residue, modulus, lower, threshold=3000):
    domain = Domain(residue, modulus, lower)
    pending = deque((state, domain) for state in starts())
    seen = set(pending)
    edges, processed, accepting = 0, 0, []
    while pending and len(seen) < threshold:
        state, dom = pending.popleft(); processed += 1
        odd = odd_domain(state, dom)
        if odd is not None: accepting.append(odd.record())
        for target, td, _, _, even in transitions(state, dom):
            edges += 1
            if even is not None: accepting.append(even.record())
            if (target, td) not in seen:
                seen.add((target, td)); pending.append((target, td))
    return {"base_domain": domain.record(), "state_threshold": threshold,
            "status": "state_threshold_incomplete" if pending else "complete_domain_graph",
            "states_seen": len(seen), "sources_expanded": processed,
            "edges_generated": edges, "pending_sources": len(pending),
            "accepting_domains_seen": accepting,
            "scope": "A pending frontier gives no all-width exclusion."}


def main():
    rows = [probe(*params) for params in [(154, 256, 154), (26, 128, 154), (90, 128, 90)]]
    sources = ["scripts/probe_quotient_core_domains.py", "scripts/parametric_core_bases.py"]
    report = {"status": "two_completed_domains_and_one_capped_adjacent_domain",
              "rows": rows,
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}}
    (ROOT/"results/quotient_core_domain_exploration.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
