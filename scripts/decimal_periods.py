"""Classify long stretches of periodic decimal growth through period 53."""

from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_dawn as dawn, decimal_exclusion as exclusion  # noqa: E402
from scripts import decimal_gauge as gauge, decimal_outlook as outlook  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

BIN = ROOT/"build/native"
REPORT = ROOT/"results/decimal_periods.json"
WORDS = ROOT/"results/decimal_periods.txt"
PLAN = ROOT/"results/decimal_periods_windows.json"
ENGINES = ("decimal_periods", "audit_decimal_periods")
LAST = 53
CAP = 7_200_000
SHORT = 13
OPEN = {"0001": 2, "00001110001": 3, "000100011": 4}


def digest(s):
    return sha256(s.encode()).hexdigest()


def canonical(w):
    return (1 <= len(w) <= LAST and not set(w)-{"0", "1"}
            and all(w < w[i:]+w[:i] for i in range(1, len(w))))


@cache
def rotations(k):
    """Number of primitive binary words of length k, up to rotation."""
    # Every length-k word has a unique primitive root with length dividing k.
    return (2**k - sum(i*rotations(i) for i in range(1, k) if k%i == 0))//k


@cache
def small_words(length, limit=SHORT):
    """Independent four-pair test, without determinization or cycle detection."""
    sums, _, _ = gauge.prefix_table()
    possible = outlook.masks("LookTen")[0]
    check(length >= 2*limit+10, "record too short")

    @cache
    def successors(q):
        return [(bit, tuple(out)) for c in (0, 1) for bit, _, out in [dawn.evaluate(q, c)]]

    def matches(w):
        # Move to the least rotation, losing at most p-1 steps.
        n = length-len(w)+1
        seq = (w*((n+len(w)-1)//len(w)))[:n]
        if any(not (possible >> int(seq[j:j+10], 2) & 1) for j in range(len(w))):
            return False
        a = sums[int(seq[:9], 2)]
        states = {(a, *v) for v in product(range(19), repeat=3)}
        for j, bit in enumerate(seq):
            b = int(bit)
            outer = sums[int(seq[j+1:j+10], 2)] if j+10 <= n else None
            states = {v for q in states for g, v in successors(q)
                      if g == b and (outer is None or v[0] == outer)}
            if not states:
                return False
        return True

    return {w for k in range(1, limit+1) for i in range(1 << k)
            if canonical(w := f"{i:0{k}b}") and matches(w)}


def one_window(p, a, b, d, cuts):
    check(0 <= a <= 1_024 and 0 <= b <= 1_200 and 1 <= d <= 100, "run size")
    j, l, r = 1, a, b
    segments = []
    for start, u, v in cuts:
        check(j < start < d and 0 <= u <= l and 0 <= v <= r, "interval change")
        segments.append((start-1, l, r))
        j, l, r = start, u, v
    if d > 1:
        segments.append((d-1, l, r))
    return p, a, b, [(0, segments)]


def runs(data):
    possible = small_words(163, 15)
    test = data["runs"]
    check(set(test) <= possible, "unneeded run")
    length = max(l+r+len(w) for w, (l, r, *_) in test.items())
    first = max(l+r+len(w) for w, (l, r, *_) in test.items() if len(w) <= SHORT)
    kept = possible-set(test)
    check(length == 492 and first == 163 and len(kept) == 9, "run thresholds")
    check({len(w) for w in kept} == {2, 4, 7, 9, 11, 12, 14}, "remaining periods")
    return {w: [one_window(0, *row)] for w, row in test.items()}, sorted(kept, key=lambda w: (len(w), w))


def plans(data):
    """Each entry gives the first empty layer, with optional interval changes."""
    a, b = data["left"], data["right"]
    check((a, b) == (118, 236), "short-period margins")
    depth = data["depths"]
    check(set(depth) == {w for w in small_words(163, 15) if len(w) <= SHORT},
          "wrong list of short-period words")
    changes = {(w, p): rows for w, p, rows in data["cuts"]}
    check(len(changes) == len(data["cuts"]), "duplicate plan")
    jobs, remaining = {}, []
    for w, bounds in depth.items():
        check(len(bounds) == len(w), "missing phase")
        jobs[w] = []
        for p, d in enumerate(bounds):
            if d is None:
                remaining.append((w, p))
                continue
            check(1 <= d <= 100, "unexpected depth")
            jobs[w].append(one_window(p, a, b, d, changes.pop((w, p), [])))
    check(not changes and sorted(remaining) == sorted(OPEN.items()), "unaccounted phase")
    return jobs


def native(tool, *opts, stdin="", threads=3):
    return subprocess.check_output([str(BIN/tool), *map(str, opts)], input=stdin, text=True,
                                   env=dict(os.environ, OMP_NUM_THREADS=str(threads),
                                            OMP_WAIT_POLICY="PASSIVE", MALLOC_ARENA_MAX="3"))


def open_checks(jobs, threads, marked, gap=0):
    check(gap == 0 or marked and gap > 0, "bad second mark")
    flags = ["pair", gap] if gap else ([] if marked else ["runs"])
    request, expected = [], []
    for word, tests in jobs.items():
        lines = native("decimal_exclusion", *flags, stdin=exclusion.encode(tests, word), threads=threads)
        reports = exclusion.consume(tests, lines)
        rows = iter(lines.splitlines())
        for (p, a, b, rounds), report in zip(tests, reports, strict=True):
            cuts = list(exclusion.intervals(rounds[0][1]))
            check(report["last_column"] == len(cuts)+1, "unexpected exclusion depth")
            request.append(f"{word} {p} {-a} {b+1} {len(cuts)}")
            counts = [word, str(p)]
            for _, l, r in cuts:
                request.append(f"{l} {r}")
                counts.append(next(rows).split()[6])
            check(next(rows).endswith(" empty"), "missing signed exclusion")
            expected.append(" ".join([*counts, "empty"]))
        check(next(rows, None) is None, "trailing window data")
    audit = flags if flags else ["windows"]
    out = native(ENGINES[1], *audit, stdin="\n".join(request)+"\n")
    check(out.splitlines() == expected, "ordinary carries give different layers")
    return len(expected), digest(out)


def windows(data, threads):
    check(sorted(tuple(map(int, row.split()))
                 for row in native("decimal_exclusion", "rules").splitlines())
          == exclusion.rules(), "signed gates")
    jobs, remain = runs(data)
    size, proof = open_checks(jobs, threads, False)
    tests, counts = open_checks(plans(data), threads, True)
    return dict(left=data["left"], right=data["right"], tests=tests,
                runs=size, runs_sha256=proof, through_13=163, through_15=492,
                remaining_words=remain,
                window=data["left"]+data["right"]+1, possible_phases=OPEN,
                max_columns=max(x for t in data["depths"].values() for x in t if x),
                plan_sha256=sha256(PLAN.read_bytes()).hexdigest(), counts_sha256=counts)


def list_words(output, limit):
    heading, *seq = output.splitlines()
    key, bound = heading.split()
    check(key == "bound" and int(bound) >= 2*limit-1, "missing initial bound")
    check(seq == sorted(set(seq)) and all(canonical(w) and len(w) <= limit for w in seq),
          "invalid necklace list")
    return int(bound), seq


def rows(output, seq, cap):
    result = {}
    for w, row in zip(seq, output.splitlines(), strict=True):
        s, d, size, flags, l, r = row.split()
        d, size, flags, l, r = map(int, (d, size, flags, l, r))
        check(s == w and 0 <= d <= 64 and 0 <= size <= cap and min(l, r) >= 0, "row")
        check(0 <= flags < 1 << len(w) and (size or not flags), "phase mask")
        result[w] = (d, size, flags, l, r)
    return result


def stage(seq, outputs, cap):
    """Require the same vertex counts and marked phases. The clocks use different pass orders."""
    a, b = (rows(data, seq, cap) for data in outputs)
    kept = {}
    barrier = 0
    for w in seq:
        d, size, flags, l, r = a[w]
        h, count, marks, u, v = b[w]
        check((d, size, flags) == (h, count, marks), "cyclic tests disagree")
        if size:
            kept[w] = (d, flags, max(l, u), max(r, v))
        else:
            # A run of this length covers at least one interior step of every phase.
            barrier = max(barrier, len(w)+max(l+r, u+v))
    return kept, dict(cap=cap, tested=len(seq), surviving=len(kept),
                      unmarked=sum(not f for _, f, _, _ in kept.values()),
                      rejection_bound=barrier, sha256=[digest(data) for data in outputs])


def encode(kept):
    """One line per remaining primitive rotation. Bit i marks addition i."""
    return "".join(f"{w} {d} {m} {l} {r}\n" for w, (d, m, l, r) in sorted(kept.items()))


def profile(kept):
    words = Counter(map(len, kept))
    empty = Counter(len(w) for w, (_, v, _, _) in kept.items() if not v)
    return dict(words=len(kept), unmarked=sum(empty.values()),
                phases=sum(v.bit_count() for _, v, _, _ in kept.values()),
                left=max(row[2] for row in kept.values()), right=max(row[3] for row in kept.values()),
                sha256=digest(encode(kept)),
                columns=["length", "primitive_up_to_rotation", "retained", "unmarked"],
                by_period=[[p, rotations(p), words[p], empty[p]] for p in range(1, LAST+1)])


def separation(values):
    check(len(values) == 2 and all(len(row) == 6 for row in values), "gap reports")
    x, y = values
    check(x[:4] == y[:4] == [1803951, 4, 24, 1], "gap test")
    return dict(word="0001", depth=13, vertices=x[0], phase=2, minimum_gap=x[2],
                residues_mod_12=[0], left=max(x[4], y[4]), right=max(x[5], y[5]))


def summary(catalogues, tested, times, small):
    pairs = [list_words(s, LAST) for s in catalogues]
    seq = pairs[0][1]
    check(seq == pairs[1][1] and len(seq) == 91231, "cyclic words on four pairs")
    check({w for w in seq if len(w) <= SHORT} == set(plans(small["plan"])), "short words")
    kept, report = stage(seq, tested, CAP)
    check([w for w in sorted(kept, key=lambda w: (len(w), w)) if len(w) <= 15]
          == small["result"]["remaining_words"], "cyclic and open tests differ")
    check(len(kept) == 750 and report["unmarked"] == 316, "census")
    check(all(all(c == "0" for i, c in enumerate(w) if m >> i & 1)
              for w, (_, m, _, _) in kept.items()), "marked growing phase")
    check(all(d >= 4 for d, _, _, _ in kept.values()), "completed depth")
    headers = [p[0] for p in pairs]
    data = dict(four_pairs=len(seq), four_pair_bounds=headers, graph=report,
                bound=max(*headers, report["rejection_bound"]), census=profile(kept),
                short=small["result"], separation=separation(times))
    return data, encode(kept)


def verify_files(data, plan, text):
    kept = {}
    for line in text.splitlines():
        word, d, m, l, r = line.split()
        check(canonical(word) and word not in kept, "invalid word")
        d, m, l, r = map(int, (d, m, l, r))
        check(4 <= d <= 64 and 0 <= m < 1 << len(word) and min(l, r) >= 0, "record")
        kept[word] = d, m, l, r
    check(encode(kept) == text and profile(kept) == data["census"], "census summary")
    check(len(kept) == data["graph"]["surviving"] == 750, "word count")
    check(data["graph"]["tested"] == data["four_pairs"] == 91231, "first projection")
    check(data["bound"] == max(*data["four_pair_bounds"], data["graph"]["rejection_bound"]),
          "record length")
    check(data["short"]["plan_sha256"] == sha256(PLAN.read_bytes()).hexdigest(), "window file")
    jobs = plans(plan)
    check(data["short"]["remaining_words"] == runs(plan)[1], "run list")
    check(sum(map(len, jobs.values())) == data["short"]["tests"] == 125, "phase count")
    check(data["short"]["possible_phases"] == OPEN, "open phases")
    check({w for w in kept if len(w) <= SHORT} <= set(jobs), "missing short word")
    check(all(kept[w][1] == 1 << p for w, p in OPEN.items()), "short-period mask")


def collect(threads):
    cats = [native(tool, "list", LAST) for tool in ENGINES]
    copy = "".join(w+"\n" for w in list_words(cats[0], LAST)[1])
    scans, times = [], []
    for tool in ENGINES:
        print("Checking", tool, flush=True)
        scans.append(native(tool, "check", CAP, threads, stdin=copy))
        times.append(list(map(int, native(tool, "spacing").split())))
    plan = json.loads(PLAN.read_text())
    return summary(cats, scans, times, {"plan": plan, "result": windows(plan, threads)})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--windows", action="store_true", help="replay the short-period windows")
    parser.add_argument("--search", action="store_true", help="recompute the entire census and windows")
    parser.add_argument("--write", action="store_true", help="recompute and replace the full report")
    args = parser.parse_args()
    check(1 <= args.threads <= 64, "thread limit")
    plan = json.loads(PLAN.read_text())
    if args.search or args.write:
        data, text = collect(args.threads)
        verify_files(data, plan, text)
        store(REPORT, data, args.write)
        if args.write:
            WORDS.write_text(text)
        else:
            check(text == WORDS.read_text(), "different words")
    else:
        data = json.loads(REPORT.read_text())
        verify_files(data, plan, WORDS.read_text())
        if args.windows:
            check(windows(plan, args.threads) == data["short"], "window transcript")
            times = [list(map(int, native(tool, "spacing").split())) for tool in ENGINES]
            check(separation(times) == data["separation"], "spacing")
    print(data["census"]["words"], "remaining words,", data["census"]["unmarked"],
          "without marks,", data["short"]["tests"], "window exclusions.")


if __name__ == "__main__":
    main()
