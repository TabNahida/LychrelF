"""Join and check the independent full-digit replay of the decimal 196 orbit.

Saved data are fingerprints of the runs. To redo the additions, pass
--engine cuda_orbit (or decimal_orbit for the CPU). Each call starts
from the full integer printed by its predecessor.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_far as far, decimal_orbit as orbit  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_replay.json"
STOPS = tuple(j*1_000_000 for j in (*range(2, 27, 2), *range(50, 101, 2)))


def run(engine, word, steps):
    r = subprocess.run([orbit.db.ENGINE/engine, "-", str(steps)], input=word+"\n",
                       text=True, capture_output=True)
    check(r.returncode == 0, engine+" failed "+r.stderr[-300:])
    return r.stdout


def combine(start, growth, trace, word):
    """Reconstruct the exact five-line transcript, counting shared terms once."""
    bits = "".join(growth)
    first = "".join(trace)
    check(len(first) == 1+len(bits) and len(word) == len(start)+bits.count("1"), "join")
    counts = Counter(first)
    high = max(orbit.ALPHABET.index(c) for c in counts)
    hist = " ".join(str(counts[orbit.encode(k)]) for k in range(high+1))
    return f"growth {bits}\nhits\nmismatch {hist}\nfirst {first}\nlast {word}\n"


def join(source, stops, start="196", checkpoints=()):
    """source(j, previous_word, step_count) supplies one segment as text."""
    previous = 0
    word, growth, trace = start, [], []
    segments, joined = [], {}
    for j, end in enumerate(stops):
        check(end > previous, "non-increasing time")
        text = source(j, word, end-previous)
        bits, first, last, _ = orbit.parse(text, end-previous, seed=word)
        check(not j or first[0] == trace[-1][-1], "mismatch at a shared time")
        segments.append(dict(start=previous, stop=end, width=len(last),
                             integer_sha256=orbit.digest(last), transcript_sha256=orbit.digest(text)))
        growth.append(bits)
        trace.append(first if j == 0 else first[1:])
        previous, word = end, last
        if end in checkpoints:
            joined[end] = combine(start, growth, trace, word)
    check(set(joined) == set(checkpoints), "missing checkpoint")
    return segments, joined


def audit(source, reference=None):
    data = json.loads(far.REPORT.read_text())
    known = {item["orbit"]["steps"]: item["orbit"] for item in data["endpoints"]}
    segments, joined = join(source, STOPS, checkpoints=known)
    for end, transcript in joined.items():
        expected = known[end]
        check(orbit.report(transcript, end, extension=expected["continuation"]["steps"])
              == expected, "different orbit at step "+str(end))
    if reference is not None:
        check(joined[STOPS[-1]].encode("ascii") == reference.read_bytes(), "reference differs")
    return dict(seed=196, base=10, steps=STOPS[-1], segments=segments,
                combined_sha256=orbit.digest(joined[STOPS[-1]]))


def validate(data):
    far_data = json.loads(far.REPORT.read_text())
    known = {r["orbit"]["steps"]: r["orbit"] for r in far_data["endpoints"]}
    check((data["seed"], data["base"], data["steps"]) == (196, 10, STOPS[-1]), "metadata")
    t, width = 0, 3
    for segment, end in zip(data["segments"], STOPS, strict=True):
        check((segment["start"], segment["stop"]) == (t, end) and
              width <= segment["width"] <= width+end-t, "timeline")
        for name in ("integer_sha256", "transcript_sha256"):
            digest = segment[name]
            check(len(digest) == 64 and len(bytes.fromhex(digest)) == sha256().digest_size, name)
        t, width = end, segment["width"]
        if t in known:
            check(width == known[t]["digits"] and
                  segment["integer_sha256"] == known[t]["integer_sha256"], "endpoint")
    check(data["combined_sha256"] == known[t]["transcript_sha256"], "overall transcript")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--engine", choices=("decimal_orbit", "cuda_orbit"))
    group.add_argument("--segments", nargs="+", type=Path, help="ordered local transcripts")
    p.add_argument("--reference", type=Path, help="compare every byte with the main transcript")
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    if not (args.engine or args.segments):
        if args.write or args.reference:
            p.error("--write and --reference require a source for the segments")
        validate(json.loads(REPORT.read_text()))
        print("Checked the saved timeline and endpoint fingerprints.")
        return
    if args.segments:
        check(len(args.segments) == len(STOPS), "segment count")

    def obtain(i, word, steps):
        if args.engine:
            return run(args.engine, word, steps)
        return args.segments[i].read_bytes().decode("ascii")

    data = audit(obtain, args.reference)
    validate(data)
    store(REPORT, data, args.write)
    print("Reconciled", len(STOPS), "segments through step", STOPS[-1])


if __name__ == "__main__":
    main()
