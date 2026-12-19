"""Rebuild every symbolic layer with the original 256-carry equations.

Does not import the new transition elimination or its search traversal.
Also checks each retained positive path against independent integer columns.
"""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import time

from parametric_core_bases import Affine, Domain, odd_domain, starts, transitions
from validate_core_return_automaton import direct_return, independent_edges

ROOT = Path(__file__).resolve().parents[1]


def fingerprint(frontier):
    rows = []
    for state, domain in frontier:
        rows.append(json.dumps(([state[0].a, state[0].c, state[0].denominator],
                                [state[1].a, state[1].c, state[1].denominator],
                                list(state[2:]), domain.record()), separators=(",", ":")))
    return sha256(b"".join(row.encode()+b"\n" for row in sorted(rows))).hexdigest()


def audit_layers(data):
    frontier = {(state, Domain()) for state in starts()}
    accepted, checks, minimum = Counter(), [], {}
    started = time.monotonic()
    maximum_width = data["maximum_core_width"]

    def acceptance(domain, width, parity):
        if domain is None:
            return
        assert domain.lower == domain.upper
        accepted[domain.lower, width, parity] += 1
        minimum[domain.lower] = min(minimum.get(domain.lower, width), width)

    for depth in range((maximum_width+1)//2):
        width, following, edge_count = 2*depth+1, set(), 0
        saved = data["layers"][depth]
        assert saved["depth"] == depth and saved["odd_core_width"] == width
        assert saved["symbolic_states"] == len(frontier)
        assert saved["frontier_sha256"] == fingerprint(frontier)
        for state, domain in frontier:
            acceptance(odd_domain(state, domain), width, "odd")
            if width+1 > maximum_width:
                continue
            for target, next_domain, low, high, even in transitions(state, domain):
                edge_count += 1
                following.add((target, next_domain))
                acceptance(even, width+1, "even")
        assert edge_count == saved["symbolic_edges"]
        assert saved["next_symbolic_states"] == len(following)
        assert saved["next_frontier_sha256"] == fingerprint(following)
        assert sum(accepted.values()) == saved["cumulative_accepting_paths"]
        row = {"depth": depth, "states_rebuilt": len(frontier), "edges_rebuilt": edge_count,
               "next_states_rebuilt": len(following), "elapsed_seconds": time.monotonic()-started}
        checks.append(row)
        print(json.dumps(row), flush=True)
        frontier = following
    recorded = Counter((r["integer_witness"]["base"], r["width"], r["center_parity"])
                       for r in data["accepting_paths"])
    assert accepted == recorded
    assert {str(k): v for k, v in sorted(minimum.items())} == data["isolated_bases_and_minimum_widths"]
    return checks


def audit_paths(data):
    path_edges = 0
    for record in data["accepting_paths"]:
        base = record["integer_witness"]["base"]
        states = [(Affine(*s["low_digit"]).value(base), Affine(*s["high_image_digit"]).value(base),
                   *s["carries"]) for s in record["symbolic_state_path"]]
        assert states[0] in {(s[0].value(base), s[1].value(base), *s[2:]) for s in starts()}
        word = record["integer_witness"]["digits_most_first"]
        assert [Affine(*a).value(base) for a in record["affine_digits_most_first"]] == word
        assert record["width"] == len(word)
        value = 0
        for digit in word:
            assert 0 <= digit < base
            value = base*value+digit
        assert value == int(record["integer_witness"]["value"])
        assert direct_return(value, base, len(word))
        for i, (source, target) in enumerate(zip(states, states[1:])):
            choices = [edge for edge in independent_edges(base, source)
                       if edge[:3] == (target, word[-i-2], word[i])]
            assert len(choices) == 1
            if record["center_parity"] == "even" and i == len(states)-2:
                assert choices[0][3]
            path_edges += 1
        if record["center_parity"] == "odd":
            p, t, cl, cr, dl, dr, el, er, hl, hr = states[-1]
            y = 2*t+el-base*er
            assert cl == cr and dl == dr and 0 <= y < base and 2*y+hl == p+base*hr
    return {"accepted_paths": len(data["accepting_paths"]), "numeric_path_edges": path_edges,
            "integer_four_half_step_returns": len(data["accepting_paths"])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=ROOT/"results/parametric_core_layers_width15.json")
    parser.add_argument("--output", type=Path, default=ROOT/"results/parametric_core_layers_validation.json")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    assert data["status"] == "exact_all_base_bounded_width_classification"
    assert data["base_cutoff"] is None and not data["state_cap_reached"]
    for name, expected in data["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected
    layers, paths = audit_layers(data), audit_paths(data)
    sources = ["scripts/validate_parametric_core_layers.py", "scripts/parametric_core_bases.py",
               "scripts/validate_core_return_automaton.py", str(args.input.relative_to(ROOT))]
    result = {"status": "complete_symbolic_reconstruction_and_integer_path_audit_passed",
              "maximum_core_width": data["maximum_core_width"], "base_cutoff": None,
              "layers": layers, "positive_paths": paths,
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
              "scope": "Every saved symbolic frontier and acceptance rebuilt using the original exhaustive 256-carry transition generator; no finite base sampling is used for completeness."}
    args.output.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "positive_paths": paths}))


if __name__ == "__main__":
    main()
