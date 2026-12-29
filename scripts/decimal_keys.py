"""Sharp two-step multiplicity and large classes with guaranteed palindrome-free intervals."""
from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_grid as grid, decimal_orbit as orbit, decimal_strip as strip  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_keys.json"
LEAN = ROOT/"results/decimal_keys_lean.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits",
    "MiddleFlat", "MiddleGrowth", "StripStep", "StripChain", "StripDigits", "StripMerge",
    "DecimalStrip", "StripCover", "ColumnTape", "KeyTransfer", "KeyUpper", "KeyLabel",
    "KeySeed", "KeyFamily", "MiddleDefect", "MiddleBound", "MaximumWord", "MaximumFactor",
    "MaximumTime", "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep",
    "GuardReference", "GuardTime", "GuardFirst", "MarkerHit", "MarkerBand", "DecimalFront",
    "DecimalSweep", "MarkerBudget", "MarkerRun", "DecimalMass", "DecimalBands",
    "DecimalSchedules", "DecimalPrices", "DecimalTypical", "KeyGuard", "KeyParents",
    "KeyCount", "DecimalKeys",
)
KEYS = tuple("DecimalKeys."+name for name in (
    "lasting", "maximum", "abundance", "upper", "example_bound", "protected_steps", "zone",
    "few", "pack_same", "split_bad", "flat_unique", "rise_unique", "fullness", "membership",
    "separate", "address_seed", "code", "matched", "double", "adjacent", "bounded", "recover",
    "injective", "determined", "key_unique", "center_unique", "alternatives", "invariance",
    "decode", "cases_at", "formula", "same",
)) + ("DecimalTypical.guarded",)


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


WIDTH = 100001
STEPS = 1_000_000


def label(w, i):
    j = min(i, w-1-i)
    if j in (0, 3):
        return 1
    return 8 if j < 3 else 4+(j+w//2+1)%2


def seed(w, a, labels=label):
    check(w >= 2 and 0 <= a < 9*11**(w//2-1), "address out of range")
    a, v = divmod(a, 9)
    word = bytearray(w)
    word[0], word[-1] = 49+v, 57-v
    for j in range(1, w//2):
        k = labels(w, j)
        a, v = divmod(a, 11)
        big = int(v > k)
        word[j], word[-1-j] = 48+v-big, 48+k-v+10*big
    if w%2:
        k = labels(w, w//2)
        word[w//2] = 48+(k+9*(k%2))//2
    return word.decode("ascii")


def horizon(w):
    length = w//2-5 if w%2 == 0 else w-9
    return (61*length-332)//45+3 if 61*length >= 332 else 0


def threshold(w):
    check(w >= 2, "short input")
    m = w//2-1
    return 9*11**m, 3**m+4**m


def step_word(x):
    return bytes(v+48 for v in grid.digits(grid.sums(x))).decode("ascii")


def small(w):
    """Group actual growing starts by their second image."""
    check(2 <= w <= 5, "brute-force width")
    out = Counter()
    for x in range(10**(w-1), 10**w):
        y = strip.step(x)
        if y >= 10**w:
            out[strip.step(y)] += 1
    limit = threshold(w)[0]
    z = strip.orbit(int(seed(w, 0)), 2)
    check(max(out.values()) == out[z] == limit, "two-step bound")
    block = [int(seed(w, a)) for a in range(limit)]
    check(len(set(block)) == limit and {strip.orbit(x, 2) for x in block} == {z}, "addressing")
    return dict(width=w, growing=sum(out.values()), maximum=limit,
                maximizing_targets=sum(n == limit for n in out.values()), example=z)


def prefix(w):
    """Check the exact guard interval and its flanks from the first image."""
    x = seed(w, 1)
    y = step_word(x)
    p = grid.sums(y)
    end = w//2 if w%2 == 0 else w-4
    check(w >= 14 and len(y) == w+1 and y[0] == "1" and y[-1] == "0", "outside digits")
    check(p[2] == 16 and max(p[4], p[end]) < 9 and
          p[5:end] == b"\x09"*(end-5), "guard interval")
    stop = horizon(w)
    if stop:
        check(45*(stop-3)+332 <= 61*(end-5) < 45*(stop-2)+332, "horizon")
    return dict(width=w, run=end-5, through=stop,
                seed_sha256=orbit.digest(x), first_sha256=orbit.digest(y),
                second_sha256=orbit.digest(step_word(y)))


def transcript(word, text, n):
    growth, first, last, histogram = orbit.parse(text, n, seed=word)
    return dict(steps=n, gains=growth.count("1"), final_width=len(last), mismatch=histogram,
                final_sha256=orbit.digest(last), transcript_sha256=orbit.digest(text),
                growth_sha256=orbit.digest(growth), first_sha256=orbit.digest(first))


def run(engine, word, n):
    proc = subprocess.run([orbit.db.ENGINE/engine, "-", str(n)], input=word+"\n",
                          text=True, capture_output=True)
    check(proc.returncode == 0, engine+" failed, "+proc.stderr[-500:])
    return proc.stdout


def long(cuda=False):
    word = seed(WIDTH, 1)
    cpu = run("decimal_orbit", word, STEPS)
    if cuda:
        check(cpu == run("cuda_orbit", word, STEPS), "different CUDA transcript")
    return transcript(word, cpu, STEPS)


def report(record):
    checks = [prefix(w) for w in (21, 44, 1000, WIDTH)]
    limit, bad = threshold(WIDTH)
    check(10**52069 < limit < 10**52070 and bad*10**21967 < limit < bad*10**21968,
          "decimal estimates")
    check(record["steps"] == STEPS and sum(record["mismatch"]) == STEPS+1 and
          WIDTH+record["gains"] == record["final_width"], "summary")
    return dict(small=[small(w) for w in range(2, 6)], guards=checks, continuation=record)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--long", action="store_true", help="compute the million-step CPU record")
    p.add_argument("--cuda", action="store_true", help="compare CPU and GPU at every step")
    p.add_argument("--write", action="store_true")
    p.add_argument("--lean", action="store_true")
    args = p.parse_args()
    if args.long or args.cuda or args.write:
        record = long(args.cuda)
    else:
        record = json.loads(REPORT.read_text())["continuation"]
    store(REPORT, report(record), args.write)
    print("Checked the two-step maxima, guard intervals and example sizes.")
    if args.lean:
        with TemporaryDirectory() as tmp:
            replay(args.write, Path(tmp))


if __name__ == "__main__":
    main()
