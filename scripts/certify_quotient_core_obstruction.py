"""Complete all-width symbolic rejection on b=26 modulo 128, b>=154."""

from collections import deque
from hashlib import sha256
import json
from pathlib import Path

from parametric_core_bases import Domain, odd_domain, starts
from parametric_core_recurrence import transitions

ROOT = Path(__file__).resolve().parents[1]


def construct():
    domain = Domain(26, 128, 154)
    keys = [(state, domain) for state in starts()]
    identifiers = {key: i for i, key in enumerate(keys)}
    pending = deque(range(len(keys)))
    rows = []
    while pending:
        index = pending.popleft()
        state, dom = keys[index]
        assert index == len(rows)
        assert odd_domain(state, dom) is None
        edges = []
        for target, td, low, high, even in transitions(state, dom):
            assert even is None
            key = (target, td)
            if key not in identifiers:
                identifiers[key] = len(keys); keys.append(key)
                pending.append(identifiers[key])
            edges.append({"target": identifiers[key], "high_digit": high.record()})
        rows.append({"id": index, "state": [state[0].record(), state[1].record(), list(state[2:])],
                     "domain": dom.record(), "odd_acceptance": None, "edges": edges})
        if len(keys) > 1000:
            raise RuntimeError("incomplete symbolic graph: state cap reached")
    assert len(rows) == 48 and sum(len(r["edges"]) for r in rows) == 48
    sources = ["scripts/certify_quotient_core_obstruction.py", "scripts/parametric_core_bases.py",
               "scripts/parametric_core_recurrence.py"]
    return {"status": "complete_all_width_symbolic_rejection", "base_domain": domain.record(),
            "initial_states": [0, 1, 2, 3], "state_cap": 1000, "cap_reached": False,
            "states": rows, "state_count": len(rows), "edge_count": 48,
            "odd_acceptances": 0, "even_acceptances": 0,
            "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
            "scope": "Every core width and every base b=26+128*k with k>=1, for the specified four-half-step returning-core equation. The separate base26 positive witness completes the classification on that progression."}


def main():
    data = construct()
    path = ROOT / "results/quotient_core_obstruction.json"
    path.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({key: value for key, value in data.items() if key not in ("states", "sources_sha256")}))


if __name__ == "__main__":
    main()
