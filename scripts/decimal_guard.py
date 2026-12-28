"""Lift the finite decimal 196 computation to arbitrary middle words.

The generator and the audit of the uncertain sums are separate programs.
Orbit replay (also available on CUDA) verifies the cuts and mismatches.
Python checks *all* possibilities in shorter prefixes without packed lanes.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_orbit as orbit, decimal_bounds as db  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/decimal_guard.json"
RUNS = ((16_667, 100_000, 4096), (166_667, 1_000_000, 4096),
        (1_666_667, 10_000_000, 6144))
CUT = struct.Struct("<IHBB")


def image(q, carry):
    """Compute both streams on an entire supplied prefix, including zeros."""
    n = len(q)
    a = sum(x*10**i for i, x in enumerate(q))
    b = sum(x*10**i for i, x in enumerate(reversed(q)))+carry
    high = str(b).zfill(n)
    low = str(a).zfill(n)[::-1]
    return len(high)-n, tuple(int(x)+int(y) for x, y in zip(high[:n], low))


def small(k, steps, limit):
    """No boundary formulas. Recompute *whole* prefixes for both carries."""
    n = 196
    m, tails = 3+k, {()}
    work, layers = 0, 0
    data = bytearray()
    for _ in range(steps):
        work += len(tails)
        layers += len(next(iter(tails)))
        word = str(n)
        q = tuple(int(x)+int(y) for x, y in zip(word, reversed(word)))
        prefix = (q+(0,)*m)[:m]
        j = max(i for i in range(m) if prefix[i] != 9)
        carry = sum(a*10**i for i, a in enumerate(prefix[:j]))//10**j
        data.extend(CUT.pack(m, m-1-j, prefix[j], carry))
        nxt = n+int(word[::-1])
        w = str(nxt)
        r = tuple(int(x)+int(y) for x, y in zip(w, reversed(w)))
        check(w != w[::-1], "palindromic reference")
        pos = next(i for i, (x, y) in enumerate(zip(w, reversed(w))) if x != y)
        outputs = set()
        fixed = m
        for tail in tails:
            for b in (0, 1):
                e, z = image(prefix+tail, b)
                check(e == len(w)-len(word), "width not forced")
                outputs.add(z)
                while z[:fixed] != (r+(0,)*fixed)[:fixed]:
                    fixed -= 1
        # The low digits through m-1 are deterministic. Equal sums at
        # these positions therefore also give equal high digits.
        check(pos < fixed, "unprotected first mismatch")
        for width in range(12, -1, -1):
            tails = {row[fixed:fixed+width] for row in outputs}
            if len(tails) <= limit:
                break
        m = fixed
        n = nxt
    return bytes(data), (steps, len(str(n)), m, work, layers)


def guard(path, k, t, limit):
    with path.open("xb") as f:
        run = subprocess.run([db.ENGINE/"decimal_guard", str(k), str(t), str(limit)],
                             stdout=f, stderr=subprocess.PIPE, text=True)
    check(run.returncode == 0, "guard generation failed "+run.stderr[-200:])
    tag, *fields = run.stderr.splitlines()[-1].split()
    check(tag == "checked" and len(fields) == 5 and path.stat().st_size == CUT.size*t,
          "unfinished calculation")
    return tuple(map(int, fields))


def trajectory(path, t, gpu=False):
    return db.run("cuda_orbit" if gpu else "decimal_orbit", 196, t, "--cuts", path)


def audit(path, literal, k, t, limit):
    return tuple(map(int, db.run("audit_decimal_guard", path, literal, k, t, limit).split()))


def reject(run):
    try:
        run()
    except ValueError:
        return
    raise ValueError("failed to reject a damaged example")


def controls(work, cuda=False):
    literal = work / "short.txt"
    for k, t, limit in ((4, 3, 32), (31, 81, 64), (50, 60, 16), (12, 40, 256), (30, 100, 128)):
        path = work / f"cuts-{t}.bin"
        data, row = small(k, t, limit)
        check(guard(path, k, t, limit) == row and path.read_bytes() == data, "literal guard")
        text = orbit.direct(196, t)
        literal.write_text(text)
        for gpu in range(1+cuda):
            check(trajectory(path, t, gpu) == text, "orbit or cut mismatch")
        check(audit(path, literal, k, t, limit) == row, "independent audit")
    # The last example has many transitions and a moving boundary.
    reject(lambda: audit(path, literal, k+1, t, limit))
    literal.write_text(text.replace("first A", "first B"))
    reject(lambda: audit(path, literal, k, t, limit))
    literal.write_text(text)
    for bad in (data[:-1], data+b"\0", data[:6]+b"\x09"+data[7:]):
        path.write_bytes(bad)
        reject(lambda: audit(path, literal, k, t, limit))
        for gpu in range(1+cuda):
            reject(lambda: trajectory(path, t, gpu))
    # This altered carry is a possible bit. It must nevertheless be
    # rejected by a literal replay with the given reference digits.
    path.write_bytes(data[:7]+bytes([data[7]^1])+data[8:])
    for gpu in range(1+cuda):
        reject(lambda: trajectory(path, t, gpu))


def record(cuts, k, t, limit, row, text):
    check(row[0] == t and row[2] > 0 and row[3] >= t and row[4] <= 12*t, "counters")
    _, _, word, counts = orbit.parse(text, t)
    check(len(word) == row[1], "reference width")
    if t in orbit.LENGTHS:
        reports = json.loads(orbit.REPORT.read_text())["trajectories"]
        check(reports[orbit.LENGTHS.index(t)] == orbit.report(text, t), "different trajectory")
    p = subprocess.run([db.ENGINE/"decimal_guard", "--extend", str(row[2])],
                       input=word+"\n", text=True, capture_output=True, check=True)
    steps, left, agreement = map(int, p.stdout.split())
    extra = orbit.continuation(word, row[2], steps)
    check((extra["final_pairs"], extra["max_agreement"]) == (left, agreement),
          "independent prefix calculation")
    return dict(zeros=k, steps=t, limit=limit, reference_width=row[1], fixed_pairs=row[2],
                tail_states=row[3], sum_of_lengths=row[4], cuts=db.digest(cuts),
                transcript_sha256=orbit.digest(text), max_agreement=len(counts)-1,
                continuation=extra)


def verify(work, run, cuda=False):
    k, t, limit = run
    cuts, literal = work/f"{t}.bin", work/f"{t}.txt"
    row = guard(cuts, k, t, limit)
    text = trajectory(cuts, t)
    with literal.open("x") as out:
        out.write(text)
    if cuda:
        check(trajectory(cuts, t, True) == text, "CUDA and CPU disagree")
    check(row == audit(cuts, literal, k, t, limit), "inconsistent counters")
    return record(cuts, k, t, limit, row, text)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--long", action="store_true")
    p.add_argument("--cuda", action="store_true")
    p.add_argument("--write", action="store_true")
    p.add_argument("--keep", type=Path)
    args = p.parse_args()
    with TemporaryDirectory() as tmp:
        controls(Path(tmp), args.cuda)
        print("Checked whole-prefix examples and damaged cuts.")
        if not args.long:
            return
        work = args.keep or Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        rows = [verify(work, run, args.cuda) for run in RUNS]
    store(REPORT, rows, args.write)
    print("Verified all", len(rows), "families with unrestricted centers.")


if __name__ == "__main__":
    main()
