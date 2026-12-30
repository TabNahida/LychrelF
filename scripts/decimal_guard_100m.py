"""Certify a free middle for the decimal orbit of 196 through 100,733,730 additions.

Use --keep DIR for fresh generation and verification or --read DIR to
repeat both audits. With --cuda, the first calculation uses cuda_pairs
and the independent replay uses cuda_orbit. The reference for the second
leg has only the known ends, and need not be an actual term of 196.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_guard as guard, decimal_replay as replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

db, orbit = guard.db, guard.orbit
REPORT = ROOT/"results/decimal_guard_100m.json"


@dataclass(frozen=True)
class Plan:
    zeros: int
    steps: int
    cap: int
    extra: int
    tail_cap: int
    chunk: int


FULL = Plan(16_666_667, 100_000_000, 6144, 733_730, 65536, 2_000_000)


def checked(log):
    rows = [s.split()[1:] for s in log.splitlines() if s.startswith("checked ")]
    check(len(rows) == 1 and len(rows[0]) == 5, "missing final counters")
    return tuple(map(int, rows[0]))


def literal(engine, seed, n, cuts):
    result = subprocess.run([db.ENGINE/engine, "-", str(n), "--cuts", cuts],
                            input=seed+"\n", text=True, capture_output=True)
    check(result.returncode == 0, "literal verification failed "+result.stderr[-180:])
    return result.stdout


def recover(cuts, total, chunk, reader):
    """Each segment is supplied the exact output of its predecessor and its own cuts."""
    check(total > 0 and chunk > 0 and cuts.stat().st_size == total*guard.CUT.size, "cut size")
    stops = [*range(chunk, total, chunk), total]
    with cuts.open("rb") as raw:
        def read(i, word, n):
            data = raw.read(n*guard.CUT.size)
            check(len(data) == n*guard.CUT.size, "truncated segment")
            return reader(stops[i], word, n, data)
        rows, full = replay.join(read, stops, checkpoints=[total])
        check(not raw.read(1), "unused cut")
    return rows, full[total]


def audit(cuts, transcript, depth, n, cap, width=0):
    opts = ["--width", width] if width else []
    return tuple(map(int, db.run("audit_decimal_guard", cuts, transcript, depth, n,
                                 cap, *opts).split()))


def middle(word, depth):
    check(depth > 0 and 2*depth <= len(word), "overlapping endpoint")
    return word[:depth]+word[-depth:]


def first(work, plan, cuda):
    path = work/"main.cuts"
    if not cuda:
        return guard.guard(path, plan.zeros, plan.steps, plan.cap)
    check(not path.exists(), "first leg already present")
    with (work/"paired.txt").open("x") as out:
        r = subprocess.run([db.ENGINE/"cuda_pairs", "196", str(plan.steps), "--guard",
                            str(plan.zeros), str(plan.cap), path],
                           stdout=out, stderr=subprocess.PIPE, text=True)
    check(r.returncode == 0, "CUDA generation failed "+r.stderr[-180:])
    return checked(r.stderr)


def second(work, plan, piece, depth):
    with (work/"tail.cuts").open("xb") as out:
        r = subprocess.run([db.ENGINE/"decimal_guard", "--seed", str(depth),
                            str(plan.extra), str(plan.tail_cap)],
                           input=piece+"\n", stdout=out, stderr=subprocess.PIPE, text=True)
    check(r.returncode == 0, "tail generation failed "+r.stderr[-180:])
    return checked(r.stderr)


def record(path, text, seed, n, cap, row):
    growth, mismatch, word, counts = orbit.parse(text, n, seed=seed)
    check(len(row) == 5 and tuple(row[:2]) == (n, len(word)) and row[2] > 0
          and row[3] >= n and 0 <= row[4] <= 12*n, "wrong audit counters")
    check(path.stat().st_size == guard.CUT.size*n, "wrong cut length")
    return dict(steps=n, cap=cap, reference_digits=len(word), fixed_pairs=row[2],
                tail_states=row[3], sum_of_lengths=row[4], cuts=db.digest(path),
                max_agreement=len(counts)-1, growth_sha256=orbit.digest(growth),
                mismatch_sha256=orbit.digest(mismatch), transcript_sha256=orbit.digest(text),
                integer_sha256=orbit.digest(word))


def suffix(cuts, transcript, depth, length=9):
    """Keep a short end of the cut certificate for the frequency estimate."""
    growth, _, _, first, word = (s.partition(" ")[2] for s in transcript.splitlines())
    check(0 < length <= len(growth) and len(first) == len(growth)+1, "bad suffix")
    check(0 < depth <= len(word)//2, "bad endpoint")
    with cuts.open("rb") as stream:
        stream.seek(-length*guard.CUT.size, 2)
        rows = guard.CUT.iter_unpack(stream.read())
        return dict(last_sums=[int(word[j])+int(word[-1-j]) for j in range(depth)],
                    steps=[[*row, int(g), orbit.ALPHABET.index(x)] for row, g, x in
                           zip(rows, growth[-length:], first[-length:], strict=True)])


def restart(engine, cuts, piece, steps, end_length):
    """Split the existing replay at a useful cut, checking both pieces."""
    at = steps-end_length
    check(0 < at < steps and cuts.stat().st_size == steps*guard.CUT.size, "restart point")
    with TemporaryDirectory() as tmp, cuts.open("rb") as stream:
        path = Path(tmp)/"part.cuts"

        def reader(j, word, n):
            path.write_bytes(stream.read(n*guard.CUT.size))
            return literal(engine, word, n, path)

        segments, joined = replay.join(reader, [at, steps], piece, checkpoints=[at, steps])
        check(not stream.read(1), "extra cuts")
        stream.seek(at*guard.CUT.size)
        depth = guard.CUT.unpack(stream.read(guard.CUT.size))[0]
        word = joined[at].splitlines()[-1][5:]
        return joined[steps], dict(step=at, fixed_pairs=depth, ends=middle(word, depth),
                                   segments=segments)


def summary(plan, cuts, text, main, tail_cuts, extra_text, tail, segments, checkpoint=None):
    a = record(cuts, text, "196", plan.steps, plan.cap, main)
    last = text.splitlines()[-1][5:]
    piece = middle(last, a["fixed_pairs"])
    b = record(tail_cuts, extra_text, piece, plan.extra, plan.tail_cap, tail)
    check(segments and segments[0]["start"] == 0 and segments[-1]["stop"] == plan.steps and
          segments[-1]["integer_sha256"] == a["integer_sha256"], "wrong joined endpoint")
    if plan == FULL:
        check(checkpoint and checkpoint["step"] == plan.extra-340 and
              checkpoint["fixed_pairs"] == 75, "restart certificate")
        b["checkpoint"] = checkpoint
        b["suffix"] = suffix(tail_cuts, extra_text, b["fixed_pairs"])
        expected = json.loads(replay.REPORT.read_text())
        check(a["transcript_sha256"] == expected["combined_sha256"], "196 replay differs")
    return dict(zeros=plan.zeros, minimum_width=2*(plan.zeros+3), splits=56,
                through=plan.steps+plan.extra, first=a, restart_sha256=orbit.digest(piece),
                second=b, segments=segments)


def verify(work, plan, *, cuda=False, read=False):
    engine = "cuda_orbit" if cuda else "decimal_orbit"
    work.mkdir(exist_ok=True, parents=True)
    cuts = work/"main.cuts"
    if not read:
        computed = first(work, plan, cuda)
    with TemporaryDirectory() as tmp:
        p = Path(tmp)/"segment.cuts"

        def reader(stop, word, n, data):
            p.write_bytes(data)
            chunk = literal(engine, word, n, p)
            print("Replayed through", stop, flush=True)
            return chunk

        segments, text = recover(cuts, plan.steps, plan.chunk, reader)
        transcript = Path(tmp)/"orbit.txt"
        transcript.write_text(text)
        if (work/"paired.txt").exists():
            check((work/"paired.txt").read_bytes() == text.encode("ascii"), "pair replay differs")
        main = audit(cuts, transcript, plan.zeros, plan.steps, plan.cap)
        check(read or main == computed, "first-leg counters")
        depth = main[2]
        piece = middle(text.splitlines()[-1][5:], depth)
        tail_cuts = work/"tail.cuts"
        if not read:
            computed = second(work, plan, piece, depth)
        if plan == FULL:
            extra, checkpoint = restart(engine, tail_cuts, piece, plan.extra, 340)
        else:
            extra, checkpoint = literal(engine, piece, plan.extra, tail_cuts), None
        transcript.write_text(extra)
        tail = audit(tail_cuts, transcript, depth, plan.extra, plan.tail_cap, len(piece))
        check(read or tail == computed, "second-leg counters")
        return summary(plan, cuts, text, main, tail_cuts, extra, tail, segments, checkpoint)


def controls(work, cuda=False):
    plan = Plan(50, 200, 128, 25, 256, 36)
    data = verify(work, plan, cuda=cuda)
    text = orbit.direct(196, plan.steps)
    check(data["first"]["transcript_sha256"] == orbit.digest(text), "first leg")
    last = text.splitlines()[-1][5:]
    depth = data["first"]["fixed_pairs"]
    piece = middle(last, depth)
    check(data["second"]["transcript_sha256"] == orbit.digest(orbit.direct(piece, plan.extra)),
          "second leg")
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--keep", type=Path)
    g.add_argument("--read", type=Path)
    p.add_argument("--cuda", action="store_true")
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    if args.write and not (args.keep or args.read):
        p.error("--write requires a full calculation")
    with TemporaryDirectory() as tmp:
        controls(Path(tmp), args.cuda)
    print("Small two-leg calculation verified.", flush=True)
    if args.keep or args.read:
        data = verify(args.keep or args.read, FULL, cuda=args.cuda, read=bool(args.read))
        store(REPORT, data, args.write)
        print("Verified through", data["through"], "additions.")


if __name__ == "__main__":
    main()
