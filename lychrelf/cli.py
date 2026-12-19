"""Bounded, reproducible reverse-and-add experiments (JSON output)."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path

from .core import digits_from_int, format_digits, is_palindrome, reverse_add
from .patterns import find_affine_cycle


def trajectory(seed, base, steps):
    """Include step zero and stop at the first palindrome or the step limit."""
    if steps < 0:
        raise ValueError("steps must be nonnegative")
    digits = digits_from_int(seed, base)
    states = [digits]
    for _ in range(steps):
        if is_palindrome(digits):
            break
        digits = reverse_add(digits, base).result
        states.append(digits)
    return states


def _scan_one(job):
    seed, base, steps, pattern_steps, max_period = job
    digits = digits_from_int(seed, base)
    states = [digits] if pattern_steps else []
    for step in range(steps + 1):
        if is_palindrome(digits):
            return {"seed_decimal": seed, "status": "palindrome_found",
                    "steps_completed": step, "final_length": len(digits)}
        if step == steps:
            break
        digits = reverse_add(digits, base).result
        if step + 1 <= pattern_steps:
            states.append(digits)
    result = {"seed_decimal": seed, "status": "unresolved_within_limit",
              "steps_completed": steps, "final_length": len(digits)}
    if states:
        result["pattern"] = find_affine_cycle(states, max_period=max_period)
        if result["pattern"] is not None:
            from .proofs import certify_seed
            result["certificate"] = certify_seed(seed, base, result["pattern"])
            if result["certificate"]["status"] == "proved_by_symbolic_family":
                result["status"] = "proved_by_symbolic_family"
    return result


def run_scan(start, stop, base, steps, workers=1, pattern_steps=0, max_period=12):
    """Scan decimal integer seeds in [start, stop), using bounded CPU workers."""
    digits_from_int(start, base)
    if stop <= start or steps < 0 or workers < 1 or pattern_steps < 0 or max_period < 1:
        raise ValueError("invalid range, steps, worker count, or pattern parameters")
    jobs = ((seed, base, steps, min(pattern_steps, steps), max_period)
            for seed in range(start, stop))
    counts = Counter()
    unresolved = []
    proved = []
    histogram = Counter()

    def collect(results):
        for result in results:
            counts[result["status"]] += 1
            if result["status"] == "unresolved_within_limit":
                unresolved.append(result)
            elif result["status"] == "proved_by_symbolic_family":
                proved.append(result)
            else:
                histogram[result["steps_completed"]] += 1

    if workers == 1:
        collect(map(_scan_one, jobs))
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            collect(pool.map(_scan_one, jobs, chunksize=32))
    return {
        "base": base, "seed_range_decimal": [start, stop],
        "range_stop_exclusive": True, "step_limit": steps,
        "workers": workers, "pattern_step_limit": min(pattern_steps, steps),
        "counts": dict(counts),
        "palindrome_step_histogram": dict(sorted(histogram.items())),
        "unresolved": unresolved,
        "proved": proved,
        "note": "A finite survivor is not a proof of being a Lychrel number. "
                "Seeds may share a trajectory; this scan does not deduplicate them.",
    }


def parser():
    root = argparse.ArgumentParser(description=__doc__)
    commands = root.add_subparsers(dest="command", required=True)
    for name in ("trace", "patterns", "block-patterns", "scan", "study"):
        p = commands.add_parser(name)
        if name == "study":
            p.add_argument("--bases", type=int, nargs="+", default=list(range(2, 17)))
        else:
            p.add_argument("--base", type=int, default=10)
        p.add_argument("--steps", type=int, default=200)
        p.add_argument("--output", type=Path)
        if name not in ("scan", "study"):
            p.add_argument("seed", type=int, help="starting integer written in decimal")
        if name in ("patterns", "block-patterns", "scan", "study"):
            p.add_argument("--max-period", type=int, default=12)
        if name in ("scan", "study"):
            p.add_argument("--start", type=int, default=1)
            p.add_argument("--stop", type=int, default=1000, help="exclusive decimal seed bound")
            p.add_argument("--workers", type=int, default=1)
            p.add_argument("--pattern-steps", type=int, default=200 if name == "study" else 0,
                           help="also inspect up to this many initial steps of each survivor")
        elif name in ("patterns", "block-patterns"):
            p.add_argument("--min-cycles", type=int, default=6)
            p.add_argument("--max-start", type=int, default=64)
            if name == "block-patterns":
                p.add_argument("--max-block-width", type=int, default=4)
    p = commands.add_parser("verify-binary")
    p.add_argument("--max-k", type=int, default=100)
    p.add_argument("--output", type=Path)
    p = commands.add_parser("examples", help="recover and certify published multibase families")
    p.add_argument("--steps", type=int, default=120)
    p.add_argument("--output", type=Path)
    p = commands.add_parser("classify", help="recheck and group certified affine families")
    p.add_argument("input", type=Path)
    p.add_argument("--output", type=Path)
    p = commands.add_parser("power-family", help="generate and certify a power-of-two-base family")
    p.add_argument("--base", type=int, required=True)
    p.add_argument("--min-k", type=int, default=2)
    p.add_argument("--output", type=Path)
    p = commands.add_parser("symbolic-orbit", help="explore one affine RLE template with exact edges")
    p.add_argument("input", type=Path, help="JSON object describing the initial affine phase")
    p.add_argument("--base", type=int, required=True)
    p.add_argument("--max-steps", type=int, default=64)
    p.add_argument("--output", type=Path)
    return root


def main(argv=None):
    argparser = parser()
    args = argparser.parse_args(argv)
    try:
        if args.command == "symbolic-orbit":
            from .symbolic_orbits import explore_affine_orbit
            initial = json.loads(args.input.read_text(encoding="utf-8"))
            result = explore_affine_orbit(args.base, initial, args.max_steps)
        elif args.command == "power-family":
            from .powers import power_of_two_phases, power_of_two_seed
            from .proofs import certify_seed
            phases = power_of_two_phases(args.base, args.min_k)
            seed = power_of_two_seed(args.base, args.min_k)
            proposal = {"start_step": 0, "period": len(phases), "phases": phases}
            result = {"base": args.base, "minimum_k": args.min_k,
                      "seed_decimal": seed, "parameter": "k = minimum_k + m; m >= 0",
                      "pattern": proposal, "certificate": certify_seed(seed, args.base, proposal),
                      "proof_document": "docs/power-of-two-family.md",
                      "novelty_claimed": False}
            result["status"] = result["certificate"]["status"]
        elif args.command == "classify":
            from .families import classify_scan
            result = classify_scan(json.loads(args.input.read_text(encoding="utf-8")))
        elif args.command == "examples":
            from .examples import KNOWN_EXAMPLES, parse_seed
            from .proofs import certify_seed
            examples = {2: {"digits": "10110", "source": "https://oeis.org/A058042/a058042.txt",
                            "expected_period": 4}, **KNOWN_EXAMPLES}
            rows = []
            for base, example in examples.items():
                seed = parse_seed(example["digits"], base)
                states = trajectory(seed, base, args.steps)
                proposal = find_affine_cycle(states)
                row = {"base": base, **example, "seed_decimal": seed,
                       "pattern": proposal, "steps_completed": len(states) - 1}
                if proposal is not None:
                    row["certificate"] = certify_seed(seed, base, proposal)
                rows.append(row)
            result = {"known_examples": rows, "note": "Published constructions, not new discoveries."}
        elif args.command == "verify-binary":
            from .binary import verify_binary_family
            result = verify_binary_family(args.max_k)
        elif args.command == "scan":
            result = run_scan(args.start, args.stop, args.base, args.steps,
                              args.workers, args.pattern_steps, args.max_period)
        elif args.command == "study":
            result = {
                "study": "bounded_multibase_affine_run_search",
                "bases": [run_scan(args.start, args.stop, base, args.steps,
                                   args.workers, args.pattern_steps, args.max_period)
                          for base in dict.fromkeys(args.bases)],
                "note": "Same decimal seed interval in each base. Known constructions "
                        "may be rediscovered; no novelty claim. Absence of a certificate "
                        "does not imply nonexistence of Lychrel numbers in that base.",
            }
        else:
            states = trajectory(args.seed, args.base, args.steps)
            result = {"base": args.base, "seed_decimal": args.seed,
                      "step_limit": args.steps, "steps_completed": len(states) - 1,
                      "status": ("palindrome_found" if is_palindrome(states[-1])
                                 else "unresolved_within_limit")}
            if args.command == "block-patterns":
                from .block_patterns import find_block_cycle
                from .proofs import certify_block_seed
                result["pattern"] = find_block_cycle(
                    states, args.max_period, args.min_cycles, args.max_start,
                    args.max_block_width)
                result["note"] = "A bounded aligned-chunk search; a missing pattern does not exclude other structures."
                if result["pattern"] is not None:
                    result["certificate"] = certify_block_seed(args.seed, args.base, result["pattern"])
                    if result["certificate"]["status"] == "proved_by_symbolic_block_family":
                        result["status"] = "proved_by_symbolic_block_family"
            elif args.command == "patterns":
                result["pattern"] = find_affine_cycle(
                    states, args.max_period, args.min_cycles, args.max_start)
                result["note"] = ("Finite pattern detection only. No match does not "
                                  "exclude other structures or a later match.")
                if result["pattern"] is not None:
                    from .proofs import certify_seed
                    result["certificate"] = certify_seed(args.seed, args.base, result["pattern"])
                    if result["certificate"]["status"] == "proved_by_symbolic_family":
                        result["status"] = "proved_by_symbolic_family"
            else:
                rows = []
                for index, digits in enumerate(states):
                    row = {"step": index, "digits": format_digits(digits, args.base),
                           "length": len(digits), "palindrome": is_palindrome(digits)}
                    if index + 1 < len(states):
                        transition = reverse_add(digits, args.base)
                        row["carries_low_to_high"] = list(transition.carries)
                        row["overflow"] = transition.overflow
                    rows.append(row)
                result["states"] = rows
        payload = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
        if args.output:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(payload, encoding="utf-8")
        else:
            print(payload, end="")
    except (ValueError, TypeError, OSError) as exc:
        argparser.error(str(exc))


if __name__ == "__main__":
    main()
