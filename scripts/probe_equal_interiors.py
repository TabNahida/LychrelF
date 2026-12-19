"""Bounded exact searches for one or two equal, nonextreme growing digits.

Only digits lying on a nonzero doubling cycle modulo base-1 are used as
starting bulk digits. This restricts recurrent phase candidates; it does not
exclude short transient templates with other starting digits. Every accepted
orbit is certified by rational polynomial identities and universal
nonpalindromicity. A higher, fixed parameter origin is tried once when a
sampled run boundary prevents continuation or a finite palindrome parameter
may be excluded. No origin is increased indefinitely.
"""

import argparse
from collections import Counter
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.core import int_from_digits
from lychrelf.families import equivalence_witness
from lychrelf.proofs import certify_seed
from lychrelf.symbolic_orbits import explore_affine_orbit


def bulk_period(base, digit):
    """Return the exact doubling period, or None if the digit is transient."""
    if not 1 <= digit <= base - 2:
        raise ValueError("bulk digit must be strictly between zero and base-1")
    modulus = (base - 1) // gcd(base - 1, digit)
    if modulus % 2 == 0:
        return None
    value, period = 2 % modulus, 1
    while value != 1:
        value = 2 * value % modulus
        period += 1
    return period


def bulk_dynamics(base, digit):
    """Give the exact modular transient and eventual nonextreme period."""
    if not 1 <= digit <= base - 2:
        raise ValueError("bulk digit must be strictly between zero and base-1")
    modulus = (base - 1) // gcd(base - 1, digit)
    odd_part, transient = modulus, 0
    while odd_part % 2 == 0:
        odd_part //= 2
        transient += 1
    if odd_part == 1:
        return {"digit": digit, "reduced_modulus": modulus,
                "transient_doublings": transient, "odd_part": odd_part,
                "eventual_nonextreme_cycle": False,
                "carry_boundary_at_step": transient - 1}
    value, period = 2 % odd_part, 1
    while value != 1:
        value = 2 * value % odd_part
        period += 1
    return {"digit": digit, "reduced_modulus": modulus,
            "transient_doublings": transient, "odd_part": odd_part,
            "eventual_nonextreme_cycle": True, "eventual_bulk_period": period}


def make_phase(prefix, digit, suffix, minimum_k, core=None):
    runs = [(x, 1, 0) for x in prefix] + [(digit, minimum_k, 1)]
    if core is not None:
        runs += [(x, 1, 0) for x in core] + [(digit, minimum_k, 1)]
    runs += [(x, 1, 0) for x in suffix]
    merged = []
    for value, initial, growth in runs:
        if merged and merged[-1][0] == value:
            old = merged[-1]
            merged[-1] = (value, initial + old[1], growth + old[2])
        else:
            merged.append((value, initial, growth))
    return {"phase": 0, "digits_most_first": [d for d, _, _ in merged],
            "initial_lengths": [u for _, u, _ in merged],
            "growth_per_cycle": [v for _, _, v in merged]}


def candidates(base, digit):
    """Enumerate the exact two bounded template classes documented in the note."""
    alphabet = sorted({0, 1, base - 1, digit, base - 1 - digit})
    prefixes = [()]
    suffixes = [()]
    for width in (1, 2):
        prefixes.extend(word for word in product(alphabet, repeat=width)
                        if word[0] != 0 and word[-1] != digit)
        suffixes.extend(word for word in product(alphabet, repeat=width)
                        if word[0] != digit)
    for prefix in prefixes:
        for suffix in suffixes:
            yield "one_growing_run", prefix, None, suffix
    for leading in range(1, base):
        for middle in range(base):
            if middle == digit:
                continue  # Otherwise the two runs merge into one growing run.
            for trailing in range(base):
                yield "two_equal_growing_runs", (leading,), (middle,), (trailing,)


def phase_value(phase):
    return tuple(d for d, u in zip(phase["digits_most_first"], phase["initial_lengths"])
                 for _ in range(u))[::-1]


def may_benefit_from_larger_origin(report):
    if report["reason"].startswith("successor_"):
        return True
    if report["reason"] == "phase_can_be_palindrome":
        return report["phase_checks"][-1]["nonpalindrome"]["reason"] != "palindrome_for_every_parameter"
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bases", type=int, nargs="+", default=list(range(3, 17)))
    parser.add_argument("--minimum-k", type=int, default=8)
    parser.add_argument("--retry-minimum-k", type=int, default=32)
    parser.add_argument("--max-steps", type=int, default=24)
    parser.add_argument("--output", type=Path, default=Path("results/equal_interior_probe.json"))
    args = parser.parse_args()
    if (any(base < 3 for base in args.bases) or args.minimum_k < 1
            or args.retry_minimum_k <= args.minimum_k or args.max_steps < 1):
        parser.error("need bases >= 3, positive minimum k/steps, and a larger retry origin")
    controls = json.loads(Path("results/known_examples.json").read_text())["known_examples"]
    base4 = next(row for row in controls if row["base"] == 4)
    control_initial = dict(base4["pattern"]["phases"][0])
    control_initial["growth_per_cycle"] = [int(v > 0) for v in control_initial["growth_per_cycle"]]
    positive_control = explore_affine_orbit(4, control_initial, max_steps=24)
    assert positive_control["status"] == "verified_symbolic_orbit"
    assert positive_control["proposal"]["period"] == 6
    assert positive_control["parameter_stride"] == 3
    control_alignment = equivalence_witness(4, base4["pattern"]["phases"],
                                           positive_control["proposal"]["phases"])
    assert control_alignment is not None
    result = {
        "status": "bounded_equal_nonextreme_interior_search",
        "configuration": {**vars(args), "output": str(args.output)},
        "initial_parameter": "k = minimum_k + m; every integer m >= 0",
        "retry_parameter": "k = retry_minimum_k + m; every integer m >= 0",
        "bulk_filter": "1 <= d <= b-2; (b-1)/gcd(d,b-1) odd; exact doubling period <= max_steps",
        "classes": {
            "one_growing_run": "U d^k Z; U,Z empty or width1..2 over {0,1,b-1,d,b-1-d}; nonempty U starts nonzero and ends !=d; nonempty Z starts !=d",
            "two_equal_growing_runs": "u d^k v d^k z; 1<=u<b, 0<=z<b, 0<=v<b and v!=d",
        },
        "positive_control": {"source": base4["source"], "orbit_certificate": positive_control,
                             "alignment_to_reference": control_alignment},
        "summaries": [], "certificates": [],
        "limitations": [
            "Only the specified fixed-word widths, alphabets, bulk digits, and origins were searched.",
            "Initial bulk digits with a transient before their eventual cycle were excluded.",
            "One fixed retry origin does not exhaust possible domains; a rejection is not a nonexistence theorem.",
            "The positive control is a known family and is excluded from new-search hit counts.",
            "No longer repeating blocks or unequal run-length growth rates were searched.",
            "No mathematical novelty or base-ten existence result is claimed.",
        ],
    }
    started = monotonic()
    for base in dict.fromkeys(args.bases):
        eligible = [(d, bulk_period(base, d)) for d in range(1, base - 1)]
        eligible = [(d, p) for d, p in eligible if p is not None and p <= args.max_steps]
        counts, first_reasons, final_reasons, retry_reasons = Counter(), Counter(), Counter(), Counter()
        final_steps = Counter()
        palindrome_reasons = Counter()
        deepest = None
        representative_failures = {}
        hit_count = retry_count = 0
        for digit, period in eligible:
            for category, prefix, core, suffix in candidates(base, digit):
                counts[category] += 1
                initial = make_phase(prefix, digit, suffix, args.minimum_k, core)
                report = explore_affine_orbit(base, initial, args.max_steps)
                reason = report["status"] if report["status"] == "verified_symbolic_orbit" else report["reason"]
                first_reasons[reason] += 1
                origin = args.minimum_k
                if report["status"] != "verified_symbolic_orbit" and may_benefit_from_larger_origin(report):
                    retry_count += 1
                    origin = args.retry_minimum_k
                    initial = make_phase(prefix, digit, suffix, origin, core)
                    report = explore_affine_orbit(base, initial, args.max_steps)
                    reason = report["status"] if report["status"] == "verified_symbolic_orbit" else report["reason"]
                    retry_reasons[reason] += 1
                final_reasons[reason] += 1
                final_steps[report["steps_verified"]] += 1
                if reason == "phase_can_be_palindrome":
                    palindrome_reasons[report["phase_checks"][-1]["nonpalindrome"]["reason"]] += 1
                row = {"category": category, "base": base, "digit": digit,
                       "minimum_bulk_period": period, "prefix": list(prefix),
                       "core": None if core is None else list(core), "suffix": list(suffix),
                       "minimum_k": origin, "orbit_report": report}
                if report["status"] == "verified_symbolic_orbit":
                    hit_count += 1
                    seed = int_from_digits(phase_value(initial), base)
                    seed_certificate = certify_seed(seed, base, report["proposal"])
                    assert seed_certificate["status"] == "proved_by_symbolic_family"
                    row["parameter_zero_seed_certificate"] = seed_certificate
                    row["reference_comparisons"] = [
                        {"reference_seed_decimal": control["seed_decimal"],
                         "alignment": equivalence_witness(base, control["pattern"]["phases"], report["proposal"]["phases"])}
                        for control in controls if control["base"] == base
                    ]
                    result["certificates"].append(row)
                else:
                    if deepest is None or report["steps_verified"] > deepest["orbit_report"]["steps_verified"]:
                        deepest = row
                    key = reason
                    if reason == "phase_can_be_palindrome":
                        key += ":" + report["phase_checks"][-1]["nonpalindrome"]["reason"]
                    representative_failures.setdefault(key, row)
        summary = {"base": base, "eligible_bulk_digits_and_periods": [list(x) for x in eligible],
                   "bulk_dynamics_for_all_nonextreme_digits": [bulk_dynamics(base, d) for d in range(1, base - 1)],
                   "candidate_counts": dict(counts), "candidate_count": sum(counts.values()),
                   "retry_count": retry_count, "symbolic_attempt_count": sum(counts.values()) + retry_count,
                   "first_origin_reason_counts": dict(first_reasons), "retry_reason_counts": dict(retry_reasons),
                   "final_reason_counts": dict(final_reasons), "final_verified_steps_histogram": dict(final_steps),
                   "final_palindrome_reason_counts": dict(palindrome_reasons),
                   "new_search_hit_count": hit_count, "deepest_uncertified_trace": deepest,
                   "representative_failures": representative_failures}
        result["summaries"].append(summary)
        print(json.dumps({"base": base, "templates": sum(counts.values()), "retries": retry_count,
                          "hits": hit_count, "final_reasons": dict(final_reasons)}), flush=True)
    result["elapsed_seconds"] = monotonic() - started
    result["total_candidates"] = sum(row["candidate_count"] for row in result["summaries"])
    result["total_symbolic_attempts"] = sum(row["symbolic_attempt_count"] for row in result["summaries"])
    result["new_search_hit_count"] = len(result["certificates"])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Saved {args.output}", flush=True)


if __name__ == "__main__":
    main()
