"""Analyze reachable carry forcing without extending any saved Q021 prefix."""

from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.radial_plateau import entering_high_carry, radial_sums, radial_step, stable_inner_targets


def constant_runs(records, fields):
    if not records:
        return []
    output, start = [], 0
    for end in range(1, len(records)+1):
        if end == len(records) or any(records[end][key] != records[start][key] for key in fields):
            output.append({"start": start, "end": end-1, "length": end-start,
                           "value": [records[start][key] for key in fields],
                           "last_drive": records[end-1]["drive"]})
            start = end
    return sorted(output, key=lambda row: (-row["length"], row["start"]))


def projected_contexts(records, history=1, radius=1):
    seen, repeats, conflicts, first = {}, 0, 0, None
    for t in range(history-1, len(records)):
        if records[t]["drive"] is None:
            continue
        key = tuple((tuple(row["low"][:radius]), tuple(row["high"][:radius]))
                    for row in records[t-history+1:t+1])
        if key in seen:
            repeats += 1
            earlier = seen[key]
            if records[earlier]["drive"] != records[t]["drive"]:
                conflicts += 1
                first = first or [earlier, t]
        else:
            seen[key] = t
    return {"history_states": history, "boundary_radius": radius,
            "distinct_contexts": len(seen), "repeats": repeats,
            "conflicts_against_first_occurrence": conflicts, "first_conflicting_steps": first}


def trace(base, cap):
    word, radial, records = [2, 0], (2,), []
    for step in range(cap):
        result = radial_step(radial, len(word), base)
        assert radial == radial_sums(word)
        drive, depth = (entering_high_carry(radial, len(word), base)
                        if radial[0] <= base-2 else (None, None))
        if drive is not None:
            assert drive == result.first_boundaries[-2]
        row = {"step": step, "width": len(word), "a": word[0], "e": word[-1],
               "A": radial[0], "drive": drive, "drive_decisive_depth": depth,
               "continues": result.continues, "low": word[:4], "high": word[-4:][::-1]}
        if (word[0], word[-1]) == (base-4, 1) and len(word) >= 3:
            epsilon = word[-2]-word[0]
            assert epsilon in (0, 1)
            u = word[1]+epsilon
            assert u == radial[1]-base+4
            row["stable"] = {"epsilon": epsilon, "U": u,
                             "deeper_first_carry": result.first_boundaries[-3]}
            assert result.continues
            following = result.output_digits[1:]
            assert (following[0], following[-1]) == ((base-4, 1) if drive else (base-5, 1))
            if u != 3:
                assert drive == int(u >= 4)
            if u >= 4:
                next_u = following[1]+following[-2]-following[0]
                targets = stable_inner_targets(base, u, row["stable"]["deeper_first_carry"])
                assert next_u in targets
                row["stable"]["next_U"] = next_u
        records.append(row)
        word = list(result.output_digits[1:])
        if not result.continues:
            break
        radial = result.next_radial
    runs = constant_runs(records, ("a", "e"))
    stable_runs = [run for run in runs if run["value"] == [base-4, 1]]
    summary = {"base": base, "maps_analyzed": len(records), "maximum_steps": cap,
               "status": "unresolved_saved_cap" if result.continues else "plateau_exit",
               "drive_counts": dict(Counter(str(r["drive"]) for r in records)),
               "drive_decisive_depths": dict(Counter(str(r["drive_decisive_depth"]) for r in records)),
               "longest_stable_boundary_runs": stable_runs[:8],
               "stable_steps": sum("stable" in r for r in records),
               "stable_exit_steps": [r["step"] for r in records if "stable" in r and r["drive"] == 0],
               "projection_checks": [projected_contexts(records, history=h) for h in (1, 2, 4, 8, 16, 32)]
                                    +[projected_contexts(records, radius=r) for r in (2, 3)]}
    return {"summary": summary, "records": records, "terminal_digits_most_first":
            list(result.output_digits[::-1])}


def history_witnesses(rows):
    row = next(row for row in rows if row["summary"]["base"] == 1634)
    records = row["records"]
    run = next(run for run in row["summary"]["longest_stable_boundary_runs"] if run["last_drive"] == 0)
    witnesses = []
    for period in (1, 2, 4, 8, 16):
        later, earlier = run["end"], run["end"]-period
        history = earlier-run["start"]+1
        left = [(r["a"], r["e"]) for r in records[earlier-history+1:earlier+1]]
        right = [(r["a"], r["e"]) for r in records[later-history+1:later+1]]
        assert left == right and len(left) == history
        assert records[earlier]["drive"] == 1 and records[later]["drive"] == 0
        assert records[earlier]["width"] % period == records[later]["width"] % period
        witnesses.append({"base": 1634, "earlier_step": earlier, "later_step": later,
                          "identical_endpoint_history_states": history,
                          "compressed_width_modulus": period,
                          "earlier_drive": 1, "later_drive": 0,
                          "constant_endpoint_pair": [1630, 1]})
    return witnesses


def main():
    source = ROOT/"results/one_digit_plateaus.json.gz"
    with gzip.open(source, "rt") as stream:
        old = json.load(stream)
    rows = []
    for prior in old["rows"]:
        row = trace(prior["base"], prior["maps_completed"])
        assert row["terminal_digits_most_first"] == prior["terminal_digits_most_first"]
        rows.append(row)
    result = {"proof_document": "docs/reachable-plateau-carries.md",
              "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
              "source": str(source.relative_to(ROOT)), "rows": rows,
              "reachable_history_counterexamples": history_witnesses(rows),
              "scope": "Only the previously saved finite Q021 prefixes are analyzed. Opposite-sum quotient identities are all-width; observed drive restrictions and history lower bounds are finite-orbit statements. Relaxed inner forcing loops do not establish reachability or infinite continuation."}
    path = ROOT/"results/reachable_plateau_carries.json.gz"
    with gzip.open(path, "wt") as stream:
        json.dump(result, stream, separators=(",", ":"))
    summary = {key: value for key, value in result.items() if key != "rows"}
    summary["rows"] = [row["summary"] for row in rows]
    summary["full_records"] = str(path.relative_to(ROOT))
    (ROOT/"results/reachable_plateau_carries.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps({"rows": [{key: r[key] for key in ("base", "maps_analyzed", "status", "drive_counts",
                                                       "drive_decisive_depths", "stable_steps", "stable_exit_steps")}
                              for r in summary["rows"]],
                      "reachable_history_counterexamples": result["reachable_history_counterexamples"]}))


if __name__ == "__main__":
    main()
