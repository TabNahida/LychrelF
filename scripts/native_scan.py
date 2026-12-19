#!/usr/bin/env python3
"""Schedule native seed and pattern searches and certify each proposal in Python."""
import argparse
from collections import Counter
from dataclasses import astuple, dataclass
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.examples import KNOWN_EXAMPLES, parse_seed  # noqa: E402
from lychrelf.proofs import certify_block_seed, certify_seed  # noqa: E402
from scripts.native import executable  # noqa: E402

PAL = "palindrome_found"
OPEN = "unresolved_within_limit"
AFFINE = "proved_by_symbolic_family"
BLOCK = "proved_by_symbolic_block_family"
SAVED = Path("results/multibase_1_1024_steps300.json")


def require(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Job:
    base: int
    start: int
    stop: int
    steps: int
    inspect: int
    periods: int = 12
    cycles: int = 6
    latest: int = 64
    width: int = 1
    blocks: bool = False
    from_step: int = 0

    def line(self):
        fields = astuple(self)[:-2]
        require(all(type(x) is int for x in fields), "integer search bounds required")
        require(type(self.from_step) is int and self.from_step in (0, 1), "invalid first step")
        require(2 <= self.base and 0 <= self.start < self.stop and 0 <= self.inspect <= self.steps
                and self.periods > 0 and self.cycles >= 4 and self.latest >= 0 and self.width > 0
                and (self.blocks or self.width == 1), "invalid search bounds")
        return " ".join(map(str, fields)) + (" 1" if self.from_step else "") + "\n"


def successor(seed, base):
    """Compute the suffix origin independently of the native digit vectors."""
    n, rev = seed, 0
    while n:
        n, d = divmod(n, base)
        rev = rev*base+d
    return seed+rev


def time_metadata(job, seed=None):
    if not job.from_step:
        return {}
    info = dict(first_checked_step=1, pattern_origin_step=1)
    if seed is not None and job.inspect:
        info["pattern_seed_decimal"] = successor(seed, job.base)
    return info


def proposal(job, raw):
    """Translate a fitted cycle to the historical prover input, including partial cycles."""
    if raw is None:
        return None
    start, fits = raw
    period = len(fits)
    require(0 <= start <= job.latest and 1 <= period <= job.periods, "proposal location")
    end = job.inspect-job.from_step
    cycles = (end+1-start)//period
    require(cycles >= job.cycles, "insufficient validation")
    phases = []
    growing = False
    for i, (width, offset, groups) in enumerate(fits):
        require(1 <= width <= job.width and 0 <= offset < width and groups, "chunk bounds")
        for word, count, delta in groups:
            require(1 <= len(word) <= width and all(0 <= d < job.base for d in word)
                    and count > 0 and delta >= 0, "invalid run")
            growing |= delta != 0
        if job.blocks:
            pieces = [dict(word=w, initial_repeats=n, growth_per_cycle=d) for w, n, d in groups]
            phases.append(dict(phase=i, segments=pieces, chunk_width=width, prefix_length=offset))
        else:
            phases.append(dict(phase=i, digits_most_first=[w[0] for w, _, _ in groups],
                               initial_lengths=[n for _, n, _ in groups],
                               growth_per_cycle=[d for _, _, d in groups]))
    require(growing, "non-growing proposal")
    if job.blocks:
        return dict(status="empirical_block_pattern", method="aligned_chunk_runs",
                    start_step=start, period=period, fit_cycles=3, validation_cycles=cycles-3,
                    checked_through_step=end, max_block_width=job.width, phases=phases,
                    note="Finite evidence only; exact symbolic and seed-prefix checks are required.")
    return dict(status="empirical_pattern", start_step=start, period=period, fit_cycles=3,
                checked_full_cycles=cycles, validation_cycles=cycles-3, checked_through_step=end,
                parameter="m >= 0; phase j occurs at start_step + period*m + j", phases=phases,
                proof_obligations=[
                    "Prove every phase transition for every integer m >= 0.",
                    "Prove every phase is non-palindromic for every m >= 0.",
                    "Verify the finite prefix enters the family without a palindrome."])


def decode(job, stream, workers):
    suffix = " 1" if job.from_step else ""
    require(next(stream) == f"J {job.base} {job.start} {job.stop}{suffix}", "wrong job header")
    histogram, counts = Counter(), Counter()
    single = None
    last = job.start-1
    unresolved, proved = [], []
    for line in stream:
        if line == "E":
            break
        tag, *parts = line.split()
        if tag == "H":
            require(job.stop-job.start > 1 and parts and not len(parts) % 2, "bad histogram")
            for k, n in zip(parts[::2], parts[1::2]):
                require(job.from_step <= int(k) <= job.steps and int(n) > 0, "bad palindrome count")
                histogram[int(k)] += int(n)
                counts[PAL] += int(n)
        elif tag == "P":
            k, length = map(int, parts)
            require(job.stop == job.start+1 and job.from_step <= k <= job.steps and length > 0,
                    "bad stop")
            histogram[k] += 1
            counts[PAL] += 1
            single = dict(seed_decimal=job.start, status=PAL, steps_completed=k, final_length=length,
                          **time_metadata(job))
        else:
            require(tag == "U" and len(parts) == 3, "unknown result")
            seed, length = map(int, parts[:2])
            require(last < seed < job.stop and length > 0, "survivor order")
            last = seed
            row = dict(seed_decimal=seed, status=OPEN, steps_completed=job.steps, final_length=length,
                       **time_metadata(job, seed))
            pattern = proposal(job, json.loads(parts[2]))
            if job.inspect:
                row["pattern"] = pattern
            if pattern is not None:
                certify = certify_block_seed if job.blocks else certify_seed
                # A positive-step proof is exactly a strict proof from T(seed).
                proof_seed = row.get("pattern_seed_decimal", seed)
                row["certificate"] = cert = certify(proof_seed, job.base, pattern)
                if cert["status"] == (BLOCK if job.blocks else AFFINE):
                    row["status"] = cert["status"]
            counts[row["status"]] += 1
            (unresolved if row["status"] == OPEN else proved).append(row)
            if job.stop == job.start+1:
                single = row
    else:
        raise ValueError("missing end marker")
    require(sum(counts.values()) == job.stop-job.start, "incomplete job")
    result = dict(base=job.base, seed_range_decimal=[job.start, job.stop], range_stop_exclusive=True,
                  step_limit=job.steps, workers=workers, pattern_step_limit=job.inspect,
                  counts=dict(counts), palindrome_step_histogram=dict(sorted(histogram.items())),
                  unresolved=unresolved, proved=proved,
                  note="A finite survivor is not a proof of being a Lychrel number. "
                       "Seeds may share a trajectory; this scan does not deduplicate them.")
    result.update(time_metadata(job))
    return result, single


def schedule(jobs, workers=1, bin_dir=None):
    jobs = list(jobs)
    require(type(workers) is int and workers > 0, "positive worker count required")
    body = "".join(job.line() for job in jobs)
    with executable("native_scan", bin_dir=bin_dir, openmp=True, gmp=True) as exe:
        result = subprocess.run([exe, str(workers)], input=body, text=True, capture_output=True)
        require(result.returncode == 0, result.stderr.strip() or "native worker failed")
        lines = iter(result.stdout.splitlines())
        try:
            rows = [decode(job, lines, workers) for job in jobs]
        except StopIteration as exc:
            raise ValueError("truncated native output") from exc
        require(next(lines, None) is None, "unexpected trailing data")
        return rows


def run_scan(start, stop, base, steps, workers=1, pattern_steps=0, max_period=12, *, bin_dir=None,
             from_step=0):
    job = Job(base, start, stop, steps, min(steps, pattern_steps), max_period, from_step=from_step)
    return schedule([job], workers, bin_dir)[0][0]


def discovery(job, bin_dir=None):
    _, row = schedule([job], bin_dir=bin_dir)[0]
    require(row is not None, "expected one seed")
    result = dict(base=job.base, seed_decimal=job.start, step_limit=job.steps,
                  steps_completed=row["steps_completed"], status=row["status"],
                  pattern=row.get("pattern"), **time_metadata(job, job.start))
    result["note"] = ("A bounded aligned-chunk search; a missing pattern does not exclude other structures."
                      if job.blocks else "Finite pattern detection only. No match does not "
                      "exclude other structures or a later match.")
    if "certificate" in row:
        result["certificate"] = row["certificate"]
    return result


def study(bases, start, stop, steps, workers, pattern_steps, max_period, bin_dir=None, *, from_step=0):
    jobs = [Job(b, start, stop, steps, min(steps, pattern_steps), max_period, from_step=from_step)
            for b in dict.fromkeys(bases)]
    return dict(study="bounded_multibase_affine_run_search",
                bases=[result for result, _ in schedule(jobs, workers, bin_dir)],
                note="Same decimal seed interval in each base. Known constructions "
                     "may be rediscovered; no novelty claim. Absence of a certificate "
                     "does not imply nonexistence of Lychrel numbers in that base.")


def examples(steps=120, bin_dir=None):
    cases = {2: {"digits": "10110", "source": "https://oeis.org/A058042/a058042.txt",
                 "expected_period": 4}, **KNOWN_EXAMPLES}
    jobs = []
    for base, example in cases.items():
        seed = parse_seed(example["digits"], base)
        jobs.append(Job(base, seed, seed+1, steps, steps))
    rows = []
    for job, (_, result) in zip(jobs, schedule(jobs, bin_dir=bin_dir)):
        row = {"base": job.base, **cases[job.base], "seed_decimal": job.start,
               "pattern": result.get("pattern"), "steps_completed": result["steps_completed"]}
        if "certificate" in result:
            row["certificate"] = result["certificate"]
        rows.append(row)
    return dict(known_examples=rows, note="Published constructions, not new discoveries.")


def followup(path=SAVED, all_survivors=False, steps=600, max_period=24, max_start=128,
             max_block_width=4, bin_dir=None):
    jobs = []
    for block in json.loads(path.read_text())["bases"]:
        base = block["base"]
        seeds = sorted(row["seed_decimal"] for row in block["unresolved"])
        for n in seeds if all_survivors or base == 4 else seeds[:1]:
            jobs.append(Job(base, n, n+1, steps, steps, max_period, 6, max_start, max_block_width,
                            True, block.get("first_checked_step", 0)))
    results = []
    for job, (_, r) in zip(jobs, schedule(jobs, bin_dir=bin_dir)):
        row = dict(base=job.base, seed_decimal=job.start, steps_completed=r["steps_completed"],
                   last_length=r["final_length"], status=r["status"], **time_metadata(job, job.start))
        if row["status"] != PAL:
            row["pattern"] = r.get("pattern")
            if "certificate" in r:
                row["certificate"] = r["certificate"]
        results.append(row)
    return dict(source=str(path), selection=("all unresolved saved seeds" if all_survivors else
                "all unresolved base-4 seeds, smallest unresolved seed per other base"),
                step_limit=steps, max_period=max_period, max_start=max_start,
                max_block_width=max_block_width, min_cycles=6, results=results,
                note="Bounded aligned-chunk discovery; no match is not an impossibility proof.")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("scan", "study", "patterns", "block-patterns", "examples", "followup"):
        p = commands.add_parser(name)
        p.add_argument("--output", type=Path)
        p.add_argument("--bin-dir", type=Path)
        p.add_argument("--steps", type=int, default={"followup": 600, "examples": 120}.get(name, 200))
        if name == "examples":
            p.set_defaults(func=examples)
            continue
        p.add_argument("--max-period", type=int, default=24 if name == "followup" else 12)
        if name == "followup":
            p.set_defaults(func=followup)
            p.add_argument("--input", dest="path", type=Path, default=SAVED)
            p.add_argument("--all-survivors", action="store_true")
            p.add_argument("--max-start", type=int, default=128)
            p.add_argument("--max-block-width", type=int, default=4)
            continue
        p.add_argument("--from-step", type=int, choices=(0, 1), default=0,
                       help="first palindrome test (0 includes the input, 1 starts after addition)")
        if name == "study":
            p.add_argument("--bases", type=int, nargs="+", default=list(range(2, 17)))
        else:
            p.add_argument("--base", type=int, default=10)
        if name in ("scan", "study"):
            p.set_defaults(func=run_scan if name == "scan" else study)
            p.add_argument("--start", type=int, default=1)
            p.add_argument("--stop", type=int, default=1000)
            p.add_argument("--workers", type=int, default=1)
            p.add_argument("--pattern-steps", type=int, default=200 if name == "study" else 0)
        else:
            p.add_argument("seed", type=int)
            p.add_argument("--min-cycles", type=int, default=6)
            p.add_argument("--max-start", type=int, default=64)
            if name == "block-patterns":
                p.add_argument("--max-block-width", type=int, default=4)
    args = parser.parse_args(argv)
    try:
        if args.command in ("patterns", "block-patterns"):
            job = Job(args.base, args.seed, args.seed+1, args.steps, args.steps, args.max_period,
                      args.min_cycles, args.max_start, getattr(args, "max_block_width", 1),
                      args.command == "block-patterns", args.from_step)
            result = discovery(job, args.bin_dir)
        else:
            result = args.func(**{k: v for k, v in vars(args).items() if k not in ("command", "output", "func")})
        payload = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
        if args.output is None:
            print(payload, end="")
        else:
            args.output.parent.mkdir(parents=True, exist_ok=True)
            args.output.write_text(payload)
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
