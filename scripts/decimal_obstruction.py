"""Which decimal middles exclude every positive predecessor?

Two masks distinguish equal-width predecessors from those that gained
a digit. The path counts and contraction test below use only integers.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_ancestry as old  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ENGINE = old.orbit.db.ENGINE/"decimal_obstruction"
REPORT = ROOT/"results/decimal_obstruction.json"
LEAN = ROOT/"results/decimal_obstruction_lean.json"
MODULES = old.MODULES + (
    "MiddleDigits", "CenterCut", "CenterLift", "CenterRoot", "CenterState", "CenterScreen",
    "CenterMass", "CenterWords", "CenterTotals", "CenterFormula", "CenterUnion",
    "CenterTransport", "CenterBank", "CenterLow", "CenterHigh", "CenterRadius",
    "CenterError", "DecimalObstruction",
)
KEYS = tuple("DecimalObstruction."+name for name in (
    "obstruction_count", "overlap_bound", "certified", "joint_bounds", "progress", "initial",
    "common_hit", "together", "identity", "closed_form", "almost_all_odd", "almost_all_even",
    "distinct_accepted", "totals", "update", "three", "minimal", "sample", "tight", "criterion",
    "not_pal", "both", "radius", "bridge", "paths", "necessary", "check_iff",
))


def verify(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


MASKS = (1, 2, 3, 4, 5, 8, 9, 10, 12)


@cache
def outer(mask, a, b):
    """Solve for the original sum from the digit on the high side."""
    answer = 0
    for u, t, _, q in old.edges(a+b):
        if mask >> t & 1 and q+t//2 == 10*(u//2)+a:
            answer |= 1 << u
    return answer


def single(a):
    return 5 if a%2 == 0 else 10


def scan(word):
    check(all("0" <= d <= "9" for d in word), "nondecimal input")
    h, odd = divmod(len(word), 2)
    m = single(int(word[h])) if odd else 9
    for j in range(h-1, -1, -1):
        m = outer(m, int(word[j]), int(word[-1-j]))
    return m


def blocks(word):
    return not scan(word) and not scan(word[1:])


def support(n):
    check(n >= 0, "negative length")
    j, odd = divmod(n, 2)
    if not odd:
        return 2*19**j-10**j
    return 20*19**j-(90 if j%2 else 10)*162**(j//2)


def start(n):
    if n == 1:
        return Counter((a, single(a), 9) for a in range(10))
    check(n == 2, "start width")
    return Counter((a, outer(9, a, b), single(b)) for a in range(10) for b in range(10))


@cache
def step(key):
    a, full, tail = key
    return Counter((x, outer(full, x, y), outer(tail, a, y))
                   for x in range(10) for y in range(10))


@cache
def kept(key):
    return {k: v for k, v in step(key).items() if k[1] and k[2]}


def advance(hist, restrict=False):
    out = Counter()
    for key, amount in hist.items():
        for new, weight in (kept if restrict else step)(key).items():
            out[new] += amount*weight
    return out


def native(n):
    text = subprocess.run([ENGINE, str(n)], capture_output=True, text=True, check=True).stdout
    return [tuple(map(int, line.split())) for line in text.splitlines()]


def triples(values):
    check(len(values) == 1000, "missing central triples")
    for i, w in enumerate(values):
        check(0 <= w < 10**9 and (w == 0) == blocks(f"{i:03}"), "wrong witness")
        if w:
            y = str(w+int(str(w)[::-1]))
            h = (len(y)-3)//2
            check(0 <= h <= 3 and len(y) == 2*h+3 and y[h:h+3] == f"{i:03}",
                  "not a completion")
    last = max(values)
    return dict(triples=len(values), without_parent=values.count(0),
                last_input=last, last_output=last+int(str(last)[::-1]),
                last_middle=f"{values.index(last):03}")


def direct(rows):
    """The C++ rows count words by all sixteen masks and all 256 pairs."""
    check(1 <= len(rows) <= 9, "unexpected direct enumeration length")
    hist = [start(2), start(1)]
    answer = []
    for n, row in enumerate(rows, 1):
        if n > 2:
            hist[n%2] = advance(hist[n%2])
        counts, joint = Counter(), Counter()
        for (_, m, t), number in hist[n%2].items():
            counts[m] += number
            joint[m, t] += number
        a = tuple(counts[j] for j in range(16))
        b = tuple(joint[i, j] for i in range(16) for j in range(16))
        both = sum(z for (m, t), z in joint.items() if m and t)
        check(sum(a) == sum(b) == 10**n and support(n) == 10**n-counts[0], "support")
        check(joint[0, 0]+support(n)+10*support(n-1) == 10**n+both, "inclusion-exclusion")
        check(row == (n, joint[0, 0], 0 if n < 3 else 2, both)+a+b, "direct mask counts")
        answer.append(dict(width=n, supported=support(n), both=both, blockers=joint[0, 0]))
    return answer


def core(key):
    a, m, t = key
    return sum(2 <= a+i.bit_count()-j.bit_count() <= 7 for i in range(4) if m >> i & 1
               for j in range(4) if t >> j & 1)


def dot(hist, weights):
    return sum(n*weights.get(k, 0) for k, n in hist.items())


def price():
    """Compute the smallest nonnegative integral prices by monotone iteration."""
    keys = list(product(range(10), MASKS, MASKS))
    rank = {k: core(k) for k in keys}
    need = {k: abs(rank[k]-1) for k in keys}
    for _ in range(200):
        new = {k: max(need[k], (2*dot(kept(k), need)+6)//7) for k in keys}
        if new == need:
            break
        need = new
    for k in keys:
        check(set(kept(k)) <= rank.keys(), "nonclosed masks")
        check(abs(rank[k]-1) <= need[k] < 128 and rank[k] < 8, "pointwise price")
        check(dot(kept(k), rank) == 4*rank[k] and 2*dot(kept(k), need) <= 7*need[k],
              "contraction")
    for b in (1, 2):
        check(dot(start(b), rank) == 12*2**b and dot(start(b), need) == (330 if b == 1 else 848),
              "initial weights")
    check(sum(rank[a, 1 << i, 1 << j] for a, i, j in product(range(10), range(4), range(4)))
          == 96, "interior states")
    return rank, need


def check_bank(rank, need):
    rows = []
    for a in range(10):
        for m in MASKS:
            z = sum((rank[a, m, t]+8*need[a, m, t])*1024**t for t in MASKS)
            rows.append(f"  | {a}, {m} => {z}")
    src = (ROOT/"formal/CenterBank.lean").read_text()
    body = src.split("def bank : Nat → Nat → Nat\n", 1)[1].split("  | _, _ => 0", 1)[0]
    check(body.splitlines() == rows, "different Lean table")


def sequence(limit):
    """(width, support, intersection, blockers, minimal blockers)."""
    check(0 < limit, "length")
    hist = [{k: a for k, a in start(b).items() if k[1] and k[2]} for b in (2, 1)]
    last = [0, 0]
    for n in range(1, limit+1):
        i = n%2
        if n > 2:
            hist[i] = advance(hist[i], restrict=True)
        j = sum(hist[i].values())
        blocked = 10**n+j-support(n)-10*support(n-1)
        gap = blocked-100*last[i]
        k = (n-1)//2
        check(0 <= j <= min(support(n), 10*support(n-1)) and gap >= 0,
              "invalid intersection")
        check(2**k*abs(j-12*2**n) <= (330 if i else 848)*7**k, "error estimate")
        yield n, support(n), j, blocked, gap
        last[i] = blocked


def summary(limit=200):
    rank, need = price()
    check_bank(rank, need)
    chosen = []
    for n, a, j, b, gap in sequence(limit):
        if n <= 12 or n in (20, 25, 50, 100, 199, 200):
            chosen.append(dict(width=n, supported=a, both=j, blockers=b, minimal=gap))
    return dict(initial_core=[dot(start(b), rank) for b in (1, 2)],
                initial_error=[dot(start(b), need) for b in (1, 2)],
                largest_price=max(need.values()), examples=chosen)


def report(rows, values):
    check(len(rows) == 9, "short enumeration")
    full = direct(rows)
    out = summary()
    for row, example in zip(full, out["examples"]):
        check(row.items() <= example.items(), "different example")
    return dict(**out, direct=full, central_triples=triples(values))


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--full", action="store_true", help="enumerate through nine digits")
    arg.add_argument("--lean", action="store_true", help="two-kernel proof replay")
    arg.add_argument("--write", action="store_true", help="update the selected full reports")
    opts = arg.parse_args()
    check(not opts.write or opts.lean or opts.full, "select a report")
    if opts.full:
        rows = native(9)
        data = subprocess.run([ENGINE, "--triples"], capture_output=True,
                              text=True, check=True).stdout
        out = report(rows, list(map(int, data.split())))
        store(REPORT, out, opts.write)
        print("Enumerated all widths through nine and all central triples.")
    else:
        out = json.loads(REPORT.read_text())
        check(summary() == {k: out[k] for k in ("initial_core", "initial_error",
                                                "largest_price", "examples")}, "summary")
        check(out["direct"][:5] == direct(native(5)), "control enumeration")
        print("Checked through five digits, the certificate and selected counts through 200.")
    if opts.lean:
        with TemporaryDirectory() as d:
            verify(opts.write, Path(d))


if __name__ == "__main__":
    main()
