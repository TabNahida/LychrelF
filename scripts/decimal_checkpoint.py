"""Carry a decimal checkpoint forward using two complete trajectories.

The CUDA pair engine records one cut per addition. The full-digit engine
checks the cuts and must reproduce the exact five-line transcript for
each segment. A third, CPU-only program audits both incoming carries at
every cut. No saved trajectory is included in the public fingerprints.
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_chain as c  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

guard, db, orbit = c.guard, c.db, c.orbit
REPORT = ROOT/"results/decimal_checkpoint.json"
DEPTH, STEPS, COUNT = 18_500_000, 2_000_000, 50
FIELDS = ["start_pairs", "remaining", "digits", "gains", "max_agreement", "tail_states",
          "sum_of_lengths", "cuts_sha256", "transcript_sha256", "integer_sha256"]


def is_digest(s):
    return isinstance(s, str) and len(s) == 64 and all(c in "0123456789abcdef" for c in s)


def reference(path):
    h = c.previous()["first"]
    w = path.read_bytes().removesuffix(b"\n")
    check(w.isdigit() and len(w) == h["reference_digits"] and sha256(w).hexdigest() ==
          h["integer_sha256"] and h["steps"] == STEPS*COUNT, "wrong 100M checkpoint")
    return w.decode("ascii")


@dataclass(frozen=True)
class Piece:
    folder: Path
    index: int
    steps: int = STEPS
    cap: int = c.CAP
    overlap: bool = False

    def file(self, suffix):
        return self.folder/f"{self.index:03}.{suffix}"

    def paired(self, seed, depth):
        check(0 < depth <= (len(seed) if self.overlap else len(seed)//2), "checkpoint depth")
        self.folder.mkdir(exist_ok=True, parents=True)
        check(not any(self.file(name).exists() for name in ("paired", "cuts", "stats", "digits")),
              "segment already exists")
        # Only expose a segment when the engine has closed both outputs.
        with TemporaryDirectory(dir=self.folder) as d:
            path, cut = Path(d)/"paired", Path(d)/"cuts"
            with path.open("xb") as out:
                flag = "--reference" if self.overlap else "--depth"
                result = subprocess.run([db.ENGINE/"cuda_pairs", "-", str(self.steps), flag,
                                         str(depth), str(self.cap), cut],
                                        input=(seed+"\n").encode("ascii"), stdout=out,
                                        stderr=subprocess.PIPE)
            log = result.stderr.decode()
            check(result.returncode == 0, "cuda_pairs failed "+log[-280:])
            stats = guard.checked(log)
            check(cut.stat().st_size == self.steps*guard.guard.CUT.size, "incomplete cuts")
            path.rename(self.file("paired"))
            cut.rename(self.file("cuts"))
            self.file("stats").write_text(json.dumps(stats)+"\n")

    def literal(self, seed, engine="cuda_orbit"):
        check(not self.file("digits").exists(), "digit transcript already exists")
        out = guard.literal(engine, seed, self.steps, self.file("cuts"))
        check(out.encode("ascii") == self.file("paired").read_bytes(), "different trajectories")
        with self.file("digits").open("x") as dest:
            dest.write(out)

    def read(self, seed, depth, both):
        cuts = self.file("cuts")
        stats = tuple(json.loads(self.file("stats").read_text()))
        text = self.file("paired").read_bytes()
        if both:
            check(text == self.file("digits").read_bytes(), "different trajectories")
        g, first, last, hist = orbit.parse(text.decode("ascii"), self.steps, seed=seed)
        leg = c.Leg(self.folder, self.index, self.steps, self.cap)
        maximum = len(seed) if self.overlap else len(seed)//2
        check(0 < depth <= maximum and leg.depth() == depth, "cut link")
        n, width, left, cost, layers = stats
        check(n == self.steps and width == len(last) and 0 < left <= depth and
              n <= cost <= self.cap*n and 0 <= layers <= 12*n, "bad segment totals")
        check(orbit.ALPHABET.index(first[-1]) < left, "unprotected last mismatch")
        row = [depth, left, width, g.count("1"), len(hist)-1, cost, layers,
               db.digest(cuts)["sha256"], sha256(text).hexdigest(), orbit.digest(last)]
        return row, g, first, last

    def audit(self, width, row):
        if self.overlap:
            raw = db.run("audit_decimal_guard", self.file("cuts"), self.file("paired"),
                         row[0], self.steps, self.cap, "--reference", width)
            counters = tuple(map(int, raw.split()))
        else:
            counters = guard.audit(self.file("cuts"), self.file("paired"), row[0],
                                   self.steps, self.cap, width)
        check(counters == (self.steps, row[2], row[1], row[5], row[6]), "carry audit failed")


def run(folder, seed, mode, depth=DEPTH, steps=STEPS, count=COUNT, cap=c.CAP, resume=False,
        jobs=1, verbose=False, overlap=False):
    """Only verify mode audits the entire schedule of cuts. In generation mode
    resume only reuses segments already in this local working directory.
    With overlap, the reference may be shorter than the protected inputs.
    Each protected input must still have at least twice the starting depth.
    """
    check(mode in ("pairs", "digits", "verify") and 1 <= jobs <= 32 and
          steps > 0 and count > 0 and cap > 0, "invalid mode or plan")
    rows, gains, marks, pending, word = [], [], [], [], seed
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for i in range(1, count+1):
            piece = Piece(folder, i, steps, cap, overlap)
            if mode == "pairs" and not (resume and piece.file("stats").exists()):
                piece.paired(word, depth)
            if mode == "digits" and not (resume and piece.file("digits").exists()):
                piece.literal(word)
            row, bits, first, end = piece.read(word, depth, mode != "pairs")
            if mode == "verify":
                pending.append(pool.submit(piece.audit, len(word), row))
                if len(pending) >= jobs:
                    pending.pop(0).result()
            check(not marks or marks[-1][-1] == first[0], "mismatch at join")
            rows.append(row)
            gains.append(bits)
            marks.append(first[1:] if i > 1 else first)
            depth, word = row[1], end
            if verbose:
                print(mode, i, depth, len(word), row[4], row[-1][:16], flush=True)
        for future in pending:
            future.result()
    return rows, "".join(gains), "".join(marks), word


def compare_midpoint(folder, rows, g, h, previous):
    n = previous["additional"]
    check(n == STEPS*(COUNT//2) and previous["through"] == STEPS*COUNT+n and
          previous["start"] == STEPS*COUNT, "wrong overlap")
    piece = Piece(folder, COUNT//2)
    last = piece.file("digits").read_bytes().splitlines()[-1]
    check(last.startswith(b"last "), "missing midpoint")
    word = last[5:].decode("ascii")
    check(orbit.digest(word) == rows[COUNT//2-1][-1] and len(word) == previous["digits"]
          and orbit.digest(g[:n]) == previous["growth_sha256"]
          and orbit.digest(h[:n+1]) == previous["mismatch_sha256"]
          and orbit.digest(guard.middle(word, previous["remaining"])) ==
          previous["final_ends_sha256"], "150M checkpoint mismatch")
    return dict(through=previous["through"], digits=len(word), integer_sha256=orbit.digest(word),
                matched_pairs=previous["remaining"])


def summarize(folder, seed, rows, growth, first, end):
    origin = c.previous()["first"]
    start = origin["steps"]
    check(len(seed) == origin["reference_digits"] and orbit.digest(seed) == origin["integer_sha256"],
          "wrong source")
    check(len(rows) == COUNT and len(growth) == STEPS*COUNT and len(first) == len(growth)+1,
          "incomplete second interval")
    sums = c.opposite(seed.encode("ascii"), DEPTH)
    check(sums.startswith(c.load_sum_word(wide=True)), "different starting sums")
    older = json.loads(c.WIDE.read_text())
    check(older["source_sha256"] == origin["integer_sha256"], "different checkpoint")
    mid = compare_midpoint(folder, rows, growth, first, older)
    top = max(r[4] for r in rows)
    hist = Counter(first)
    counts = [hist[orbit.encode(j)] for j in range(top+1)]
    code = orbit.encode(top)
    when = [start+i for i, z in enumerate(first) if z == code]
    through = start+len(growth)
    remaining = rows[-1][1]
    final = guard.middle(end, remaining)
    p = c.prices(final)
    check(first[0] == orbit.encode(1), "wrong first mismatch at 100M")
    report = dict(start=start, start_width=len(seed), source_sha256=orbit.digest(seed),
                  depth=DEPTH, split_exponents=c.split_counts(sums),
                  sums_sha256=sha256(sums).hexdigest(), steps_per_leg=STEPS, cap=c.CAP, legs=COUNT,
                  additional=len(growth), through=through, gains=growth.count("1"), digits=len(end),
                  growth_sha256=orbit.digest(growth), mismatch_sha256=orbit.digest(first),
                  mismatch_counts=counts, max_agreement=top, times=when,
                  overlap=mid, integer_sha256=orbit.digest(end), remaining=remaining,
                  final_ends_sha256=orbit.digest(final), tail_states=sum(r[5] for r in rows),
                  endpoint=p, joint_saving=through-2*(len(end)-3)-p["joint"],
                  frequency_intercept=23*p["frequency"]+22, fields=FIELDS, segments=rows)
    report["whole_orbit"] = whole_orbit(report)
    verify_summary(report)
    return report


def whole_orbit(h):
    """Join the two inclusive histograms, counting the term at 100M once."""
    earlier = json.loads((ROOT/"results/decimal_far.json").read_text())["endpoints"][-1]["orbit"]
    left, right = earlier["first_mismatch"], h["mismatch_counts"]
    check(earlier["steps"] == h["start"] and earlier["hits"] == [] and
          earlier["integer_sha256"] == h["source_sha256"] and sum(left) == h["start"]+1,
          "previous trajectory")
    # The first two sums at this boundary are 18 and 17. The outer pair
    # is 9,9 and the next pair is unequal for every split.
    check(earlier["sums"][0].startswith("IH") and left[1] and len(right) > 1 and right[1],
          "shared endpoint")
    counts = [0]*max(len(left), len(right))
    for part in (left, right):
        for i, value in enumerate(part):
            counts[i] += value
    counts[1] -= 1
    top = len(counts)-1
    times = []
    if len(left)-1 == top:
        step, agreement = earlier["records"][-1]
        check(agreement == top and left[-1] == 1, "old maximum is not unique")
        times.append(step)
    if len(right)-1 == top:
        times.extend(h["times"])
    check(sum(counts) == h["through"]+1 and counts[-1] == len(times), "joined histogram")
    return dict(mismatch_counts=counts, max_agreement=top, times=times)


def verify_summary(h):
    src = c.previous()["first"]
    check(h["fields"] == FIELDS and h["depth"] == DEPTH and h["steps_per_leg"] == STEPS
          and h["legs"] == len(h["segments"]) == COUNT and h["cap"] == c.CAP, "plan")
    check(h["start"] == src["steps"] and h["start_width"] == src["reference_digits"]
          and h["source_sha256"] == src["integer_sha256"], "source")
    check(h["additional"] == STEPS*COUNT and h["through"] == h["start"]+h["additional"],
          "coverage")
    width, depth, total, top = h["start_width"], DEPTH, 0, 0
    for r in h["segments"]:
        before, after, m, g, j, cost, layers, *hashes = r
        check(depth == before and 0 < after <= before <= width//2 and 0 <= g <= STEPS
              and m == width+g and 0 <= j < after, "bad boundary")
        check(STEPS <= cost <= STEPS*c.CAP and 0 <= layers <= 12*STEPS
              and len(hashes) == 3 and all(is_digest(s) for s in hashes), "bad record")
        width, depth, total, top = m, after, total+cost, max(top, j)
    check(h["digits"] == width and h["gains"] == width-h["start_width"] and
          h["remaining"] == depth and h["tail_states"] == total and
          h["integer_sha256"] == h["segments"][-1][-1], "endpoint")
    check(top == h["max_agreement"] == len(h["mismatch_counts"])-1 < len(orbit.ALPHABET) and
          sum(h["mismatch_counts"]) == h["additional"]+1 and
          len(h["times"]) == h["mismatch_counts"][-1] > 0 and
          h["times"] == sorted(set(h["times"])) and
          all(isinstance(v, int) and v >= 0 for v in h["mismatch_counts"])
          and all(h["start"] <= t <= h["through"] for t in h["times"]), "first mismatch")
    for i, row in enumerate(h["segments"]):
        lo = h["start"]+i*STEPS
        check((row[4] == top) == any(lo <= t <= lo+STEPS for t in h["times"]),
              "maximum in wrong segment")
    old = json.loads(c.WIDE.read_text())
    midpoint = h["segments"][COUNT//2-1]
    check(h["overlap"] == dict(through=old["through"], digits=old["digits"],
                               integer_sha256=midpoint[-1], matched_pairs=old["remaining"])
          and old["through"] == h["start"]+STEPS*(COUNT//2)
          and midpoint[2] == old["digits"] and old["source_sha256"] == h["source_sha256"]
          and max(r[4] for r in h["segments"][:COUNT//2]) == old["max_agreement"]
          and [t for t in h["times"] if t <= old["through"]] ==
          (old["times"] if top == old["max_agreement"] else []),
          "overlap")
    check(h["whole_orbit"] == whole_orbit(h), "whole orbit")
    check(all(is_digest(h[key]) for key in ("sums_sha256", "growth_sha256", "mismatch_sha256",
                                            "final_ends_sha256")), "hash format")
    roots = json.loads((ROOT/"results/decimal_middle_roots.json").read_text())
    check(roots["start"] == h["start"] and roots["width"] == h["start_width"] and
          roots["integer_sha256"] == h["source_sha256"] and
          [r["sums_sha256"] for r in roots["examples"] if r["depth"] == DEPTH] ==
          [h["sums_sha256"]], "different sums in the root count")
    p = h["endpoint"]
    check(37 <= depth and len(p["sums"]) == 37 and p["sums"][0] > 0 and
          all(isinstance(q, int) and 0 <= q <= 18 for q in p["sums"]), "endpoint sums")
    check(0 <= p["joint"] <= 5 and 0 <= p["frequency"] <= 103 and
          h["joint_saving"] == h["through"]-2*(width-3)-p["joint"] and
          h["frequency_intercept"] == 23*p["frequency"]+22, "prices")
    check(set(h["split_exponents"]) == {"2", "3", "5", "7"} and
          all(isinstance(v, int) and old["split_exponents"][p] <= v <= 3*DEPTH
              for p, v in h["split_exponents"].items()),
          "split factors")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    for opt in ("pairs", "digits", "verify"):
        group.add_argument("--"+opt, type=Path, metavar="DIR")
    p.add_argument("--endpoint", type=Path, help="integer at step 100,000,000")
    p.add_argument("--resume", action="store_true", help="reuse local generator outputs")
    p.add_argument("--jobs", type=int, default=1, help="parallel CPU tail audits")
    p.add_argument("--write", action="store_true", help="save a fully rechecked report")
    opts = p.parse_args()
    folder = opts.pairs or opts.digits or opts.verify
    check(not opts.write or opts.verify, "--write requires --verify")
    check(not opts.resume or opts.pairs or opts.digits, "resume only applies to generation")
    if not folder:
        verify_summary(json.loads(REPORT.read_text()))
        print("Checked summary consistency only. See --help to replay both trajectories.")
        return
    check(opts.endpoint, "provide --endpoint")
    seed = reference(opts.endpoint)
    mode = "verify" if opts.verify else "pairs" if opts.pairs else "digits"
    data = run(folder, seed, mode, resume=opts.resume, jobs=opts.jobs, verbose=True)
    if opts.verify:
        result = summarize(folder, seed, *data)
        store(REPORT, result, opts.write)
        print("Through", result["through"], "additions,", result["digits"], "digits.")


if __name__ == "__main__":
    main()
