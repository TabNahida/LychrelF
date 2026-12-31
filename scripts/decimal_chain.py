"""Replay the protected ends of 196 in successive, shorter decimal references.

The archived input consists only of opposite sums. To connect them to 196
independently, pass the 100-millionth integer from the earlier replay.
The per-leg proofs are full-digit additions plus a separate carry audit.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_guard_100m as guard, decimal_trade as trade  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

db, orbit = guard.db, guard.orbit
ARCHIVE = ROOT/"results/decimal_chain.xz"
REPORT = ROOT/"results/decimal_chain.json"
DEPTH = 3_750_000
STEPS, LEGS, CAP = 100_000, 200, 6144
MORE = ROOT/"results/decimal_chain_extra.xz"
WIDE = ROOT/"results/decimal_chain_150m.json"
WIDE_DEPTH, WIDE_LEGS = 9_250_000, 500


def opposite(a, depth):
    check(2*depth <= len(a) and depth > 0, "overlapping ends")
    return bytes(x+y-96 for x, y in zip(a[:depth], a[-depth:][::-1]))


def previous():
    report = json.loads(guard.REPORT.read_text())
    check(report["first"]["steps"] == guard.FULL.steps and
          report["second"]["steps"] == guard.FULL.extra, "old horizon")
    return report


def from_endpoint(path, info, depth=DEPTH):
    value = path.read_bytes().removesuffix(b"\n")
    check(value.isdigit() and len(value) == info["reference_digits"] and
          sha256(value).hexdigest() == info["integer_sha256"], "100M endpoint")
    return opposite(value, depth)


def load_sum_word(endpoint=None, wide=False):
    data = lzma.decompress(ARCHIVE.read_bytes())
    check(len(data) == DEPTH and data[:2] == bytes((18, 17)) and max(data) <= 18, "sum word")
    if wide:
        data += lzma.decompress(MORE.read_bytes())
        check(len(data) == WIDE_DEPTH and max(data) <= 18, "longer sum word")
    if endpoint:
        check(data == from_endpoint(endpoint, previous()["first"], len(data)), "endpoint sums disagree")
    return data


def representative(data):
    """Choose one admissible split per sum. Both ends are written most significant digit first."""
    check(data and data[0] and max(data) <= 18, "invalid sums")
    left = bytes(48+min(x, 9) for x in range(19))+bytes(256-19)
    right = bytes(48+max(x-9, 0) for x in range(19))+bytes(256-19)
    return (data.translate(left)+data[::-1].translate(right)).decode("ascii")


def split_counts(data):
    """Prime exponents in the number of possible pairs of outside words."""
    counts = Counter(data)
    check(data and 10 <= data[0] and max(counts) <= 18, "a leading sum over nine is required")
    factors = Counter()
    for q, n in counts.items():
        z = min(19-q, q+1)
        for p in (2, 3, 5, 7):
            while z % p == 0:
                factors[str(p)] += n
                z //= p
        check(z == 1, "factorization")
    return dict(sorted(factors.items()))


@dataclass(frozen=True)
class Leg:
    folder: Path
    index: int
    steps: int
    cap: int

    @property
    def cuts(self):
        return self.folder/f"{self.index:03}.cuts"

    @property
    def transcript(self):
        return self.folder/f"{self.index:03}.txt"

    def depth(self):
        check(self.cuts.stat().st_size == self.steps*guard.guard.CUT.size, "incomplete cuts")
        with self.cuts.open("rb") as f:
            m, *_ = guard.guard.CUT.unpack(f.read(guard.guard.CUT.size))
        check(m > 0, "missing first cut")
        return m

    def generate(self, seed, scalar=False, tiles=0):
        check(not self.cuts.exists() and not self.transcript.exists(), "leg already exists")
        with self.transcript.open("xb") as out:
            mode = ["scalar"] if scalar else []
            if tiles:
                mode = ["scalar-tiles" if scalar else "tiles", str(tiles)]
            cmd = [db.ENGINE/"decimal_chain", str(len(seed)//2), str(self.steps), str(self.cap),
                   self.cuts]+mode
            result = subprocess.run(cmd, input=seed+"\n", text=True, stdout=out,
                                    stderr=subprocess.PIPE, env=dict(os.environ, OMP_WAIT_POLICY="PASSIVE"))
        check(not result.returncode, "generator failed "+result.stderr[-180:])
        return guard.checked(result.stderr)

    def replay(self, seed, generated, tiles=0):
        m = self.depth()
        check(2*m == len(seed), "wrong input depth")
        if tiles:
            cmd = [db.ENGINE/"audit_decimal_chain", str(self.steps), self.cuts, str(tiles)]
            text = subprocess.check_output(cmd, input=seed+"\n", text=True,
                                           env=dict(os.environ, OMP_WAIT_POLICY="PASSIVE"))
        else:
            text = guard.literal("decimal_orbit", seed, self.steps, self.cuts)
        check(text.encode("ascii") == self.transcript.read_bytes(), "full-digit replay disagrees")
        counts = guard.audit(self.cuts, self.transcript, m, self.steps, self.cap, len(seed))
        check(generated is None or counts == generated, "tail totals disagree")
        return self.record(seed, text, counts)

    def record(self, seed, text, counts):
        """Check transcript structure and both boundaries. The arithmetic is checked by replay."""
        g, mismatch, last, hist = orbit.parse(text, self.steps, seed=seed)
        m = len(seed)//2
        n, width, kept, tested, lengths = counts
        check(self.depth() == m and (n, width) == (self.steps, len(last)), "cut dimensions")
        check(0 < kept <= m and n <= tested <= n*self.cap and 0 <= lengths <= 12*n,
              "invalid audit totals")
        check(orbit.ALPHABET.index(mismatch[-1]) < kept, "lost endpoint")
        row = [m, kept, width, tested, lengths, len(hist)-1, db.digest(self.cuts)["sha256"],
               orbit.digest(text)]
        return row, g, mismatch


def boundary(leg, depth):
    text = leg.transcript.read_bytes().splitlines()[-1]
    check(text.startswith(b"last "), "terminal word")
    return guard.middle(text[5:].decode("ascii"), depth)


def play(folder, seed, *, count=LEGS, steps=STEPS, cap=CAP, jobs=1,
         generate=False, scalar=False, tiles=0):
    """Generate in order. Replay in parallel. Check every link in order before accepting it.

    In read-only mode the next cut proposes how much of the previous endpoint
    to retain. It is not accepted until the previous audit gives the same answer.
    """
    check(count >= 1 and steps >= 1 and 1 <= jobs <= 64 and len(seed) % 2 == 0, "replay size")
    check(0 <= tiles <= 32, "tile threads")
    if generate:
        folder.mkdir(exist_ok=True, parents=True)
    results, pending = [], deque()
    expected = len(seed)//2

    def consume():
        nonlocal expected
        row, g, first = pending.popleft().result()
        check(row[0] == expected, "incompatible protected ends")
        if results:
            check(results[-1][2][-1] == first[0], "mismatch at a join")
        expected = row[1]
        results.append((row, g, first))
        if count >= 10:
            print("Verified", len(results), "of", count, "legs.", flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for i in range(1, count+1):
            leg = Leg(folder, i, steps, cap)
            generated = leg.generate(seed, scalar, tiles) if generate else None
            pending.append(pool.submit(leg.replay, seed, generated, tiles))
            if len(pending) >= jobs:
                consume()
            if i < count:
                depth = generated[2] if generate else Leg(folder, i+1, steps, cap).depth()
                seed = boundary(leg, depth)
        while pending:
            consume()
    return results, boundary(leg, expected)


def combine(results):
    rows, gains, marks = zip(*results)
    check(all(v[1] == w[0] for v, w in zip(rows, rows[1:])), "broken depth link")
    check(all(u[-1] == v[0] for u, v in zip(marks, marks[1:])), "broken mismatch link")
    return rows, "".join(gains), marks[0][0]+"".join(s[1:] for s in marks)


def prices(word):
    """Query the two previously checked potential trees on known sums only."""
    q = opposite(word.encode("ascii"), 37)
    data = lzma.decompress(trade.proof.CODES.read_bytes())
    check(sha256(data).hexdigest() == json.loads(trade.REPORT.read_text())["sha256"],
          "joint price tree")
    joint = trade.Tree(data).lookup(q[:trade.proof.DEPTH])
    known = json.loads((db.RESULT/"density.json").read_text())
    check(db.digest(db.XZ) == known["archive"], "density archive")
    with TemporaryDirectory() as folder:
        raw, path = Path(folder)/"packed", Path(folder)/"tree"
        db.expand(db.XZ, raw)
        db.reduce_tree("unpack", 11, raw, path)
        check(db.digest(path) == {k: known[k] for k in ("sha256", "bytes")}, "density tree")
        price = db.prefix_price(path.read_bytes(), q)
    return dict(sums=list(q), joint=joint, frequency=price)



def overlap(folder, rows, growth, first):
    """Match the 120M ends and the old continuation before using the new part."""
    short = json.loads(REPORT.read_text())
    limit = LEGS*STEPS
    check(short["additional"] == limit and rows[LEGS-1][1] >= short["remaining"] and
          orbit.digest(growth[:limit]) == short["growth_sha256"] and
          orbit.digest(first[:limit+1]) == short["mismatch_sha256"], "120M overlap")
    leg = Leg(folder, LEGS, STEPS, CAP)
    check(db.digest(leg.transcript)["sha256"] == rows[LEGS-1][-1] and
          orbit.digest(boundary(leg, short["remaining"])) == short["final_ends_sha256"],
          "120M end digits")
    ext = json.loads((ROOT/"results/decimal_continuation.json").read_text())
    ref = json.loads((ROOT/"results/decimal_refine.json").read_text())
    end = limit+ext["first_steps"]
    check(ext["start"] == short["through"] and ext["start_sha256"] == short["final_ends_sha256"]
          and ext["start_digits"] == short["digits"] and
          orbit.digest(growth[limit:end]) == ext["growth_sha256"] and
          orbit.digest(first[limit:end+1]) == ext["mismatch_sha256"], "continuation mismatch")
    start = ext["checkpoint"]
    check(start == short["start"]+end and start == ref["checkpoint"] and
          ext["sums"] == ref["sums"] and
          ext["checkpoint_digits"] == short["start_width"]+growth[:end].count("1"),
          "checkpoint mismatch")

    def digits(t):
        return ext["checkpoint_digits"]+growth[end:end+t-start].count("1")

    lo, hi = ext["digits_range"]
    at = digits(ext["through"])
    check(digits(ext["exact_through"]) == ext["exact_digits"] and lo <= at <= hi and
          digits(ext["through"]+1) == ext["next_digits"] and
          ref["through"] == start+ref["guaranteed_steps"] <= short["start"]+len(growth) and
          first[end:end+ref["guaranteed_steps"]+1].isalpha(), "extension mismatch")
    return dict(checked_overlap=end, matched_pairs=short["remaining"],
                previously_ambiguous_step=ext["through"], resolved_digits=at,
                previous_horizon=ref["through"], previous_digits=digits(ref["through"]))


def history(data, results, end, wide=False, folder=None):
    rows, growth, first = combine(results)
    count = WIDE_LEGS if wide else LEGS
    check(len(data) == rows[0][0] == (WIDE_DEPTH if wide else DEPTH), "starting depth")
    check(len(rows) == count and len(growth) == count*STEPS and len(first) == len(growth)+1,
          "incomplete chain")
    initial = previous()
    a, b = initial["first"], initial["second"]
    check(orbit.digest(growth[:b["steps"]]) == b["growth_sha256"] and
          orbit.digest(first[:b["steps"]+1]) == b["mismatch_sha256"], "old extension disagrees")
    check(first[0] == "B" and first[1:].isalpha(), "initial mismatch or a visit")
    through = a["steps"]+len(growth)
    gains = growth.count("1")
    width = a["reference_digits"]+gains
    if wide:
        check(folder is not None and json.loads(REPORT.read_text())["source_sha256"] ==
              a["integer_sha256"], "100M source")
    p = prices(end)
    check(rows[-1][1]*2 == len(end), "final known ends")
    hist = Counter(first)
    longest = max(orbit.ALPHABET.index(code) for code in hist)
    times = [a["steps"]+i for i, c in enumerate(first) if c == orbit.encode(longest)]
    summary = dict(start=a["steps"], start_width=a["reference_digits"],
                source_sha256=a["integer_sha256"], archive=db.digest(ARCHIVE),
                sums_sha256=sha256(data).hexdigest(), split_exponents=split_counts(data),
                verified_overlap=b["steps"], depth=len(data), steps_per_leg=STEPS, cap=CAP,
                legs=count, additional=len(growth), through=through, gains=gains, digits=width,
                growth_sha256=orbit.digest(growth), mismatch_sha256=orbit.digest(first),
                mismatch_counts=[hist[orbit.encode(j)] for j in range(longest+1)],
                max_agreement=longest, times=times,
                remaining=rows[-1][1], final_ends_sha256=orbit.digest(end),
                tail_states=sum(row[3] for row in rows), endpoint=p,
                joint_saving=through-2*(width-3)-p["joint"],
                frequency_intercept=23*p["frequency"]+22,
                fields=["start_pairs", "end_pairs", "reference_digits", "tail_states",
                        "sum_of_lengths", "max_agreement", "cuts_sha256", "transcript_sha256"],
                segments=list(rows))
    if wide:
        summary.update(extra_archive=db.digest(MORE), **overlap(folder, rows, growth, first))
    return summary


def controls():
    """Exercise both native paths and check the joins against ordinary Python integers."""
    word = "196"+"0"*250+"196"
    for scalar in (False, True):
        with TemporaryDirectory() as folder:
            rows, end = play(Path(folder), word, count=5, steps=40, cap=2048, jobs=2,
                             generate=True, scalar=scalar)
            check((rows, end) == play(Path(folder), word, count=5, steps=40, cap=2048, jobs=2),
                  "saved replay")
            _, growth, first = combine(rows)
            text = orbit.direct(word, 200)
            g, mismatches, last, _ = orbit.parse(text, 200, seed=word)
            check((g, mismatches, guard.middle(last, len(end)//2)) == (growth, first, end),
                  "direct control")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group()
    flags.add_argument("--generate", type=Path, metavar="DIR", help="generate all legs and verify")
    flags.add_argument("--verify", type=Path, metavar="DIR", help="replay saved transcripts and cuts")
    parser.add_argument("--wide", action="store_true", help="use the longer 150-million-step plan")
    parser.add_argument("--tiles", type=int, default=0, help="workers per tiled engine, 0 disables")
    parser.add_argument("--endpoint", type=Path, help="100-millionth integer, one decimal line")
    parser.add_argument("--jobs", type=int, default=3, help="simultaneous full-digit replays")
    parser.add_argument("--write", action="store_true", help="save a full, endpoint-linked replay")
    args = parser.parse_args()
    work = args.generate or args.verify
    check(not args.write or (work and args.endpoint), "--write needs full replay with --endpoint")
    check(1 <= args.jobs <= 64 and 0 <= args.tiles <= 32, "jobs or threads")
    controls()
    data = load_sum_word(args.endpoint, args.wide)
    target = WIDE if args.wide else REPORT
    count = WIDE_LEGS if args.wide else LEGS
    if not work:
        report = json.loads(target.read_text())
        if args.wide:
            check(report["extra_archive"] == db.digest(MORE), "extra archive")
        check(report["sums_sha256"] == sha256(data).hexdigest() and
              report["archive"] == db.digest(ARCHIVE) and
              report["split_exponents"] == split_counts(data), "archived input")
        print("Checked the controls and archived sums. Use --generate or --verify for the full run.")
        return
    results, end = play(work, representative(data), count=count, jobs=args.jobs,
                        generate=bool(args.generate), tiles=args.tiles)
    report = history(data, results, end, args.wide, work)
    store(target, report, args.write)
    print("Through", report["through"], "steps,", report["digits"], "digits,",
          report["remaining"], "known pairs.")


if __name__ == "__main__":
    main()
