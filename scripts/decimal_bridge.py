"""Transfer a complete-width prefix of 196 at 62M to the 100M checkpoint.

The short reference may be read past its middle. Every protected integer
has two disjoint ends. Audit all cuts and reproduce both the reference
integers and the full transcripts of the earlier 100M calculation.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_checkpoint as cp  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_bridge.json"
START, END = 62_000_000, 100_000_000
LEGS = (END-START)//cp.STEPS


def previous():
    h = cp.c.previous()
    segments = h["segments"]
    i = START//cp.STEPS
    prior = segments[i-1]
    rest = segments[i:]
    check(prior["stop"] == START and len(rest) == LEGS and rest[-1]["stop"] == END,
          "wrong time range")
    check(all(r["start"] == START+j*cp.STEPS and r["stop"] == r["start"]+cp.STEPS
              for j, r in enumerate(rest)), "nonconsecutive segments")
    check(rest[-1]["integer_sha256"] == h["first"]["integer_sha256"], "100M join")
    return prior, rest


def reference(path):
    base, _ = previous()
    w = path.read_bytes().removesuffix(b"\n")
    check(w.isdigit() and len(w) == base["width"] and
          sha256(w).hexdigest() == base["integer_sha256"], "wrong 62M checkpoint")
    return w.decode("ascii")


def verify_rows(rows, start, prior, required):
    check(len(rows) == len(prior) and rows, "segment count")
    depth, width = start, start
    for row, known in zip(rows, prior, strict=True):
        before, after, length, gained, top, states, layers, cuts, trace, last = row
        check(0 < after <= before == depth <= width and 0 <= top < after,
              "not enough protected columns")
        steps = known["stop"]-known["start"]
        check(length == width+gained == known["width"] and 0 <= gained <= steps
              and steps <= states <= steps*cp.c.CAP and 0 <= layers <= 12*steps,
              "width or cost")
        check(cp.is_digest(cuts) and trace == known["transcript_sha256"]
              and last == known["integer_sha256"], "different reference")
        width, depth = length, after
    check(depth >= required and 2*required <= width, "insufficient final coverage")


def verify_summary(h):
    base, prior = previous()
    check(h["fields"] == cp.FIELDS and h["steps_per_leg"] == cp.STEPS
          and h["cap"] == cp.c.CAP and h["start"] == START and h["through"] == END,
          "plan")
    check(h["start_width"] == base["width"] == h["depth"] and
          h["source_sha256"] == base["integer_sha256"], "source")
    rows = h["segments"]
    verify_rows(rows, base["width"], prior, cp.DEPTH)
    check(h["remaining"] == rows[-1][1] and h["digits"] == rows[-1][2]
          and h["integer_sha256"] == rows[-1][-1] and
          h["max_agreement"] == max(r[4] for r in rows), "endpoint")
    check(h["required_at_100m"] == cp.DEPTH and h["surplus"] == h["remaining"]-cp.DEPTH,
          "interface")
    check(cp.is_digest(h["growth_sha256"]) and cp.is_digest(h["mismatch_sha256"]),
          "hash format")


def summarize(seed, rows, growth, first, end):
    check(len(growth) == END-START and len(first) == END-START+1, "coverage")
    depth = len(seed)
    data = dict(start=START, through=END, start_width=depth, depth=depth,
                source_sha256=cp.orbit.digest(seed), steps_per_leg=cp.STEPS, cap=cp.c.CAP,
                digits=len(end), remaining=rows[-1][1], integer_sha256=cp.orbit.digest(end),
                required_at_100m=cp.DEPTH, surplus=rows[-1][1]-cp.DEPTH,
                max_agreement=max(map(cp.orbit.ALPHABET.index, set(first))),
                growth_sha256=cp.orbit.digest(growth), mismatch_sha256=cp.orbit.digest(first),
                fields=cp.FIELDS, segments=rows)
    verify_summary(data)
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    for opt in ("pairs", "digits", "verify"):
        group.add_argument("--"+opt, type=Path, metavar="DIR")
    p.add_argument("--endpoint", type=Path, help="full integer after 62 million additions")
    p.add_argument("--resume", action="store_true")
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--write", action="store_true")
    opts = p.parse_args()
    folder = opts.pairs or opts.digits or opts.verify
    check(not opts.write or opts.verify, "--write requires --verify")
    check(not opts.resume or opts.pairs or opts.digits, "resume only applies to generation")
    if not folder:
        verify_summary(json.loads(REPORT.read_text()))
        print("Checked the bridge summary against the old transcript digests only.")
        return
    check(opts.endpoint, "provide --endpoint")
    seed = reference(opts.endpoint)
    mode = "verify" if opts.verify else "pairs" if opts.pairs else "digits"
    data = cp.run(folder, seed, mode, depth=len(seed), count=LEGS, resume=opts.resume,
                  jobs=opts.jobs, verbose=True, overlap=True)
    result = summarize(seed, *data)
    if opts.verify:
        store(REPORT, result, opts.write)
    print("Remaining", result["remaining"], "surplus", result["surplus"])


if __name__ == "__main__":
    main()
