"""A 1,590-digit quinary start, its length schedule and a separate basin minimum."""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, quinary_short as short, quinary_earlier as early  # noqa: E402
from scripts import quinary_basin as basin  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

DIGITS = ROOT/"results/quinary_span.txt"
REPORT = ROOT/"results/quinary_span.json"
LEAN = ROOT/"results/quinary_span_lean.json"
HISTORY = "1001110100010011010101010100"
WIDTH, STEPS = 1590, 69
KEYS = ["QuinarySpan.certified", "QuinarySpan.allWidths", "QuinarySpan.periodic",
        "QuinarySpan.sharp", "QuinarySpan.initial", "QuinarySpan.first",
        "QuinaryBasinMin.certified"]
MODULES = (*early.MODULES[:early.MODULES.index("ImagePairs")],
           "QuinaryBasinMin", "QuinarySpan", "QuinarySpanTimes")


def branch(t):
    return early.advance(tuple(map(int, early.DIGITS.read_text().strip())), t)


def search(folder):
    data = f"{short.text(branch(25))} {HISTORY} 17400\n"
    return subprocess.check_output([folder/"quinary_entrance", "--history"],
                                   input=data, text=True).strip()


def route(raw, d, steps, k, t):
    check(len(raw) == d and raw[0] != "0" and set(raw) <= set("01234"), "input")
    x, widths = raw, []
    for j in range(steps+22):
        check(x != x[::-1], "palindrome")
        if j == k:
            check(x == short.text(branch(t)), "different join")
        if j == steps:
            check(x == short.q.DIGITS.read_text().splitlines()[0], "entry")
        widths.append(len(x))
        n = int(x, 5)+int(x[::-1], 5)
        out = []
        while n:
            n, r = divmod(n, 5)
            out.append(str(r))
        x = "".join(reversed(out))
    check(all(b-a in (0, 1) for a, b in zip(widths, widths[1:])), "widths")
    return dict(length=d, entrance_steps=steps, widths=widths[:steps], join=[k, t],
                numeral_sha256=sha256(raw.encode()).hexdigest()), widths


def verify(seed):
    row, w = route(seed, WIDTH, STEPS, len(HISTORY), 25)
    small, _ = route(basin.MINIMUM.read_text().strip(), 1592, 64, 12, 14)
    changes = "".join(str(w[i+1]-w[i]) for i in reversed(range(len(HISTORY))))
    check(changes == HISTORY, "different history")
    failures = [t for t in range(STEPS) if w[t+22] != w[t]+10]
    check(failures == [0, 2, 3, 4, 6], "changed periodic onset")
    times = [w.index(d) for d in range(WIDTH, max(w)+1)]
    onset = times[4:14]
    check(times[:4] == [0, 3, 5, 7] and onset == [9, 11, 13, 14, 17, 21, 23, 24, 25, 28]
          and all(t == onset[i % 10]+22*(i//10) for i, t in enumerate(times[4:])), "first time")
    return dict(base=5, start=row, basin_minimum=small, backward=changes, start_times=times[:4],
                onset=onset, shift=10, period=22, from_step=7, failures=failures)


def files(seed, record):
    minimum = basin.MINIMUM.read_text().strip()
    return {DIGITS: seed+"\n", ROOT/"formal/QuinarySpan.lean":
            short.source(seed, record["start"], "QuinarySpan", "quinary_span"),
            ROOT/"formal/QuinaryBasinMin.lean":
            short.source(minimum, record["basin_minimum"], "QuinaryBasinMin", "quinary_span")}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--keep", type=Path)
    args = ap.parse_args()
    seed = search(args.bin_dir) if args.search else DIGITS.read_text().strip()
    record = verify(seed)
    for path, data in files(seed, record).items():
        if args.write:
            path.write_text(data)
        check(path.read_text() == data, "changed "+path.name)
    store(REPORT, record, args.write)
    print("Checked both joins and the first 91 widths", flush=True)
    if args.lean:
        with TemporaryDirectory() as folder:
            report = proof_replay.verify(args.keep or Path(folder), MODULES, KEYS)
        store(LEAN, report, args.write)
        print("Checked", report["declarations_checked"], "declarations in both kernels")


if __name__ == "__main__":
    main()
