"""Audit the radial quotient and actual-orbit history counterexamples."""

from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.radial_plateau import entering_high_carry, radial_sums, radial_step, stable_inner_targets
from validate_short_absorption_cores import fixed_digits, reference_step


def literal_reverse_add(word, base, initial=0):
    digits, carries = [], [initial]
    for i in range(len(word)):
        total = word[i]+word[len(word)-1-i]+carries[-1]
        digits.append(total % base)
        carries.append(total//base)
    return digits+[carries[-1]], carries


def small_quotient_checks():
    words = classes = drives = 0
    scopes = []
    for base in range(3, 11):
        for width in range(6):
            if base**width > 50000:
                continue
            seen = {}
            for value in range(base**width):
                v = fixed_digits(value, base, width)
                radial = radial_sums(v)
                result = radial_step(radial, width, base)
                expected = reference_step([1]+v, base)
                assert expected == (list(result.output_digits), 0)
                h, first = literal_reverse_add(v, base, 1)
                assert result.first_boundaries == tuple(first)
                assert result.continues == (h[-1] == 0)
                if result.continues:
                    following, second = literal_reverse_add(h[:-1], base)
                    assert result.output_digits == tuple([1]+following)
                    assert result.second_boundaries == tuple(second)
                    assert result.next_radial == radial_sums(following)
                if width >= 2 and radial[0] <= base-2:
                    carry, _ = entering_high_carry(radial, width, base)
                    assert carry == first[-2]
                    drives += 1
                if radial in seen:
                    assert seen[radial] == result.output_digits
                else:
                    seen[radial] = result.output_digits
                words += 1
            classes += len(seen)
            scopes.append({"base": base, "width": width, "all_input_words": base**width,
                           "distinct_opposite_sum_classes": len(seen)})
    return {"complete_input_word_comparisons": words, "distinct_quotient_classes": classes,
            "entering_carry_comparisons": drives, "scopes": scopes}


def previous_output_checks():
    outputs = endpoint_checks = stable_checks = inner_checks = 0
    for base in range(6, 15):
        for width in range(1, 5):
            if base**width > 20000:
                continue
            for value in range(base**width):
                g = fixed_digits(value, base, width)
                v, _ = literal_reverse_add(g, base)
                outputs += 1
                if v[0] <= base-2:
                    assert v[-2]-v[0] in (0, 1)
                    endpoint_checks += 1
                if len(v) < 3 or (v[0], v[-1]) != (base-4, 1):
                    continue
                result = radial_step(radial_sums(v), len(v), base)
                epsilon, u = v[-2]-v[0], v[1]+v[-2]-v[0]
                assert epsilon in (0, 1) and result.continues
                drive = result.first_boundaries[-2]
                following = result.output_digits[1:]
                assert (following[0], following[-1]) == ((base-4, 1) if drive else (base-5, 1))
                if u != 3:
                    assert drive == int(u >= 4)
                if u >= 4:
                    next_u = following[1]+following[-2]-following[0]
                    assert next_u in stable_inner_targets(base, u, result.first_boundaries[-3])
                    inner_checks += 1
                stable_checks += 1
    for base in (14, 1634):
        assert stable_inner_targets(base, 6, 1) == (6,)
        assert stable_inner_targets(base, 7, 0) == (7,)
    return {"complete_previous_reverse_add_outputs": outputs,
            "near_mirror_endpoint_relations": endpoint_checks,
            "stable_boundary_laws": stable_checks, "inner_forcing_updates": inner_checks,
            "relaxed_forcing_self_loops": [{"base": b, "U": u, "deeper_carry": g}
                                           for b in (14, 1634) for u, g in ((6, 1), (7, 0))]}


def saved_orbit_checks():
    path = ROOT/"results/reachable_plateau_carries.json.gz"
    with gzip.open(path, "rt") as stream:
        data = json.load(stream)
    source = ROOT/data["source"]
    assert hashlib.sha256(source.read_bytes()).hexdigest() == data["source_sha256"]
    with gzip.open(source, "rt") as stream:
        previous = {r["base"]: r for r in json.load(stream)["rows"]}
    maps = stable_checks = radial_updates = 0
    for row in data["rows"]:
        base = row["summary"]["base"]
        v = [2, 0]
        assert len(row["records"]) == previous[base]["maps_completed"]
        for t, record in enumerate(row["records"]):
            assert record["step"] == t and record["width"] == len(v)
            assert record["low"] == v[:4] and record["high"] == v[-4:][::-1]
            assert (record["a"], record["e"], record["A"]) == (v[0], v[-1], v[0]+v[-1])
            expected = reference_step([1]+v, base)
            result = radial_step(radial_sums(v), len(v), base)
            assert expected == (list(result.output_digits), 0)
            h, first = literal_reverse_add(v, base, 1)
            assert tuple(first) == result.first_boundaries
            if record["drive"] is not None:
                assert record["drive"] == first[-2]
                # Search backward through literal columns independently.
                high_input = 0
                for pair_sum in reversed([v[i]+v[-1-i] for i in range(1, len(v)-1)]):
                    if pair_sum != base-1:
                        high_input = int(pair_sum >= base)
                        break
                assert high_input == record["drive"]
                assert entering_high_carry(radial_sums(v), len(v), base) == (
                    record["drive"], record["drive_decisive_depth"])
            if result.continues:
                following, second = literal_reverse_add(h[:-1], base)
                assert result.output_digits == tuple([1]+following)
                assert result.next_radial == radial_sums(following)
                radial_updates += 1
            if "stable" in record:
                item = record["stable"]
                assert (v[0], v[-1]) == (base-4, 1)
                assert item["epsilon"] == v[-2]-v[0] in (0, 1)
                assert item["U"] == v[1]+item["epsilon"]
                assert item["deeper_first_carry"] == first[-3]
                if item["U"] >= 4:
                    assert item["next_U"] == following[1]+following[-2]-following[0]
                    assert item["next_U"] in stable_inner_targets(base, item["U"], first[-3])
                stable_checks += 1
            assert record["continues"] == result.continues
            v = list(result.output_digits[1:])
            maps += 1
        assert row["terminal_digits_most_first"] == list(result.output_digits[::-1])
        assert row["terminal_digits_most_first"] == previous[base]["terminal_digits_most_first"]
    main = next(row for row in data["rows"] if row["summary"]["base"] == 1634)
    records = main["records"]
    assert len(records) == 8190 and records[-1]["step"] == 8189
    for witness in data["reachable_history_counterexamples"]:
        left, right = witness["earlier_step"], witness["later_step"]
        h, modulus = witness["identical_endpoint_history_states"], witness["compressed_width_modulus"]
        assert [(r["a"], r["e"]) for r in records[left-h+1:left+1]] == [
            (r["a"], r["e"]) for r in records[right-h+1:right+1]]
        assert records[left]["width"] % modulus == records[right]["width"] % modulus
        assert records[left]["drive"] == 1 and records[right]["drive"] == 0
        assert (records[left+1]["a"], records[left+1]["e"]) == (1630, 1)
        assert (records[right+1]["a"], records[right+1]["e"]) == (1629, 1)
    return {"independent_full_orbit_maps": maps, "next_quotient_states": radial_updates,
            "reachable_stable_phase_checks": stable_checks,
            "finite_history_counterexamples": len(data["reachable_history_counterexamples"]),
            "base1634_map_cap": len(records), "all_saved_terminal_words_match": True}


def summary_checks():
    with gzip.open(ROOT/"results/reachable_plateau_carries.json.gz", "rt") as stream:
        data = json.load(stream)
    checks = 0
    for row in data["rows"]:
        records, summary = row["records"], row["summary"]
        assert summary["maps_analyzed"] == summary["maximum_steps"] == len(records)
        assert summary["drive_counts"] == dict(Counter(str(r["drive"]) for r in records))
        assert summary["drive_decisive_depths"] == dict(Counter(str(r["drive_decisive_depth"]) for r in records))
        assert summary["stable_steps"] == sum("stable" in r for r in records)
        assert summary["stable_exit_steps"] == [r["step"] for r in records if "stable" in r and r["drive"] == 0]
        for run in summary["longest_stable_boundary_runs"]:
            lo, hi = run["start"], run["end"]
            assert run["length"] == hi-lo+1 and run["last_drive"] == records[hi]["drive"]
            assert all([r["a"], r["e"]] == run["value"] for r in records[lo:hi+1])
            assert not lo or [records[lo-1]["a"], records[lo-1]["e"]] != run["value"]
            assert hi+1 == len(records) or [records[hi+1]["a"], records[hi+1]["e"]] != run["value"]
        for report in summary["projection_checks"]:
            h, radius = report["history_states"], report["boundary_radius"]
            seen, repeats, conflicts, first = {}, 0, 0, None
            for t in range(h-1, len(records)):
                if records[t]["drive"] is None:
                    continue
                key = tuple((tuple(r["low"][:radius]), tuple(r["high"][:radius]))
                            for r in records[t-h+1:t+1])
                if key not in seen:
                    seen[key] = t
                else:
                    repeats += 1
                    if records[seen[key]]["drive"] != records[t]["drive"]:
                        conflicts += 1
                        first = first or [seen[key], t]
            assert report["distinct_contexts"] == len(seen) and report["repeats"] == repeats
            assert report["conflicts_against_first_occurrence"] == conflicts
            assert report["first_conflicting_steps"] == first
            checks += 1
    return {"summaries_recomputed": len(data["rows"]), "projection_reports_recomputed": checks}


def main():
    result = {"status": "reachable_plateau_carry_audit_passed",
              "proof_document": "docs/reachable-plateau-carries.md",
              "source_sha256": {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
                                for name in ("results/reachable_plateau_carries.json.gz",
                                             "results/reachable_plateau_carries.json",
                                             "lychrelf/radial_plateau.py",
                                             "scripts/probe_reachable_plateau_carries.py",
                                             "scripts/validate_reachable_plateau_carries.py",
                                             "scripts/validate_short_absorption_cores.py")},
              "small_quotients": small_quotient_checks(),
              "previous_outputs": previous_output_checks(), "saved_orbits": saved_orbit_checks(),
              "summaries": summary_checks()}
    (ROOT/"results/reachable_plateau_carry_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({key: value for key, value in result.items() if key not in ("small_quotients", "source_sha256")}))


if __name__ == "__main__":
    main()
