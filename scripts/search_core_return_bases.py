"""Search outer-compatible bases with the four-successor core recurrence.

A completed rejecting graph is an all-width exclusion of this exact return.
A state cap is explicitly incomplete. Accepted paths are checked against
the original integer core equations, independently of the recurrence.
"""

import argparse
from collections import deque
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.core_return_recurrence import initial_states, inward_edges, odd_center
from probe_core_base_arithmetic import exact_witness
from probe_outer_bases import arithmetic_criterion


def search_base(base, state_cap=100000):
    starts = sorted(initial_states(base))
    parents = {state: None for state in starts}
    queue = deque((state, 0) for state in starts)
    processed = edge_count = maximum_depth = 0
    digest = sha256()
    best = None
    capped = False
    while queue:
        state, depth = queue.popleft()
        if best is not None and 2 * depth + 1 > best[0]:
            break
        maximum_depth = max(maximum_depth, depth)
        if odd_center(base, state):
            candidate = (2 * depth + 1, state, None)
            if best is None or candidate[0] < best[0]:
                best = candidate
        edges = sorted(inward_edges(base, state))
        digest.update(json.dumps([state, edges], separators=(",", ":")).encode() + b"\n")
        processed += 1
        edge_count += len(edges)
        for edge in edges:
            target, _, _, even = edge
            if even:
                candidate = (2 * depth + 2, state, edge)
                if best is None or candidate[0] < best[0]:
                    best = candidate
            if target not in parents:
                if len(parents) >= state_cap:
                    capped = True
                    continue
                parents[target] = (state, edge)
                queue.append((target, depth + 1))
        if capped:
            break
    complete = processed == len(parents) and not capped
    record = {
        "base": base,
        "status": ("exact_core_return_found" if best else "state_cap_incomplete" if capped
                   else "no_exact_core_return_at_any_width"),
        "state_cap": state_cap,
        "complete_reachable_graph": complete,
        "processed_states": processed,
        "discovered_states": len(parents),
        "processed_edges": edge_count,
        "maximum_processed_fold_depth": maximum_depth,
        "processed_graph_sha256": digest.hexdigest(),
    }
    if best is not None:
        record["core"] = exact_witness(base, best[1], parents, best[2])
        record["minimum_core_width_certified"] = not capped
        path = [] if best[2] is None else [best[2]]
        source = best[1]
        while parents[source] is not None:
            source, edge = parents[source]
            path.append(edge)
        record["core"]["initial_state"] = source
        record["core"]["folded_path"] = list(reversed(path))
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-base", type=int, default=152)
    parser.add_argument("--max-base", type=int, default=2000)
    parser.add_argument("--state-cap", type=int, default=100000)
    parser.add_argument("--output", type=Path, default=ROOT / "results/extended_core_return_search.json")
    args = parser.parse_args()
    if not 2 <= args.min_base <= args.max_base or args.state_cap < 4:
        parser.error("invalid range or state cap")
    start = time.monotonic()
    report = {
        "status": "running", "minimum_base": args.min_base, "maximum_base": args.max_base,
        "necessary_congruence": "base == 2 mod 12 for a compatible four-step shell",
        "selection": "All bases in range satisfying the congruence and exact outer arithmetic criterion.",
        "state_cap_per_base": args.state_cap,
        "core_width_cap": None,
        "proof_document": "docs/core-return-recurrence.md",
        "sources_sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                           for path in (ROOT / "lychrelf/core_return_recurrence.py", Path(__file__),
                                        ROOT / "scripts/probe_outer_bases.py",
                                        ROOT / "scripts/probe_core_base_arithmetic.py")},
        "outer_rejected_bases": [], "rows": [],
        "limitations": ["A capped search is not a rejecting certificate.",
                        "The core equation is only one return architecture.",
                        "A full Lychrel construction also requires the shell identities and nonpalindromicity."],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    for base in range(args.min_base, args.max_base + 1):
        if base % 12 != 2:
            continue
        outer = arithmetic_criterion(base)
        if not outer["outer_shell_exists"]:
            report["outer_rejected_bases"].append(base)
            continue
        row = search_base(base, args.state_cap)
        row["outer_arithmetic_certificate"] = outer
        report["rows"].append(row)
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(json.dumps({key: row[key] for key in
                          ("base", "status", "processed_states", "processed_edges")}
                         | {"core_width": row.get("core", {}).get("width")}), flush=True)
    report["status"] = "completed_with_explicit_per_base_status"
    report["elapsed_seconds"] = round(time.monotonic() - start, 3)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
