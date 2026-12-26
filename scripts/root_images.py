"""Verify all one-step ancestors and exclude further ancestors in nine bases.

The native search builds carry graphs and finds a short obstruction.
Small certificates are checked by independent whole-strip arithmetic and
a delayed high-column calculation in Python.
"""
from __future__ import annotations

import argparse
import json
from math import prod
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import verify_paired_preimages as paired  # noqa: E402
from scripts.native import executable  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/root_images.json"
FACTORS = {2: 2550, 3: 3560, 4: 3950, 5: 4730, 6: 4120, 8: 5240, 9: 5740,
           11: 4380, 16: 6360}
# Alternative returns of odd total sum. In an odd base they flip the
# parity of the start. Replacing by neutral pairs keeps the same width.
FLIP = {3: [3, 1, 1, 2], 5: [6, 2, 1, 3, 8, 4, 4, 1],
        9: [15, 12, 9, 8, 3], 11: [11, 6, 6, 15, 7]}


def sums(b, left, right):
    return [int(l, b)+int(r, b) for l, r in zip(left, right[::-1], strict=True)]


def value(b, word):
    result = 0
    for x in word:
        result = b*result+x
    return result


def closed(b, block, growth, carries):
    """Check a root-to-root walk without constructing any graph states."""
    m, z = len(block), list(block)
    check(m > 0 and all(0 <= q <= 2*b-2 for q in z), "strip sums")
    size = b**m
    for d, c in zip(growth, carries, strict=True):
        scale, bit = b**int(d), int(c)
        offset = scale*bit-1
        high, remainder = divmod(value(b, z)+offset*(size-1), scale)
        carry, low = divmod(value(b, reversed(z))+bit, size)
        check(not remainder and 0 <= high < size and carry == bit, "non-returning strip")
        z = [high//b**(m-1-i) % b + low//b**i % b for i in range(m)]
    check(z == [b-1]*m, "strip has not reached neutral sums")


def blocked(b, prefix, growth):
    """First impossible prefix length, or None if a predecessor is still possible.

    A state consists of the carry out of the high column, the carry into
    the low column and (only for growth) the preceding high output digit.
    The input pair sums are deliberately unrestricted at the outer edge.
    """
    check(growth in (0, 1), "growth bit")
    states = {(growth, 0, 1 if growth else None)}
    for depth, r in enumerate(prefix, 1):
        after = set()
        for h, c, pending in states:
            for q in range(2*b-1):
                C, x = divmod(q+c, b)
                for H in (0, 1):
                    y = q+H-b*h
                    if 0 <= y < b and r == x+(pending if growth else y):
                        after.add((H, C, y if growth else None))
        if not after:
            return depth
        states = after
    return None


def widths(b, bits, prefix):
    """The first output has only one possible input length."""
    low = prefix[0] % b
    if bits[0] == "1":
        # Its leading digit is 1. A same-width preimage would require
        # a positive outer sum of 1 and hence the units digit 1.
        check(low != 1, "possible same-width preimage")
    else:
        check(prefix[0] >= 2, "possible shorter preimage")
    check(any(q % 2 for q in prefix), "palindromic split not excluded")
    stops = [blocked(b, prefix, d) for d in range(2)]
    check(all(stops), "earlier ancestor not excluded")
    return stops


def multiplicities(b, profile):
    return [min(q+1, b)-max(int(i == 0), q+1-b) for i, q in enumerate(profile)]


def example(b, rows, block):
    """At the shortest displayed width use the marker and no variable walk."""
    x, core, y = rows[0][:3]
    left = "".join(paired.DIGITS[min(q, b-1)] for q in block)
    right = "".join(paired.DIGITS[max(0, q-b+1)] for q in reversed(block))
    first = w = x+left+core+right+y
    half = len(w)//2
    profile = sums(b, w[:half], w[-half:])
    count = prod(multiplicities(b, profile))
    target = paired.step(b, w)
    for hi, mid, lo, _, _ in rows[:-1]:
        check(w != w[::-1] and w.startswith(hi) and w.endswith(lo), "changed exterior")
        check(w[len(hi)+len(block):-len(lo)-len(block)] == mid, "changed core")
        w = paired.step(b, w)
    hi, mid, lo = rows[-1][:3]
    high = (b-1)*rows[-2][-1]
    check(w == hi + paired.DIGITS[high]*len(block) + mid +
          paired.DIGITS[b-1-high]*len(block) + lo, "wrong final join")
    return dict(input_length=len(first), target_length=len(target), proper_ancestors=count,
                start=first, target=target)


def verify(data, job, line, *, small=False):
    b, bits, carries, start, m, weighted = job
    fields = line.split()
    check(len(fields) >= 16 and " ".join(fields[:4]) == request(job), "wrong image job")
    n, e, bound, steps, support, root, least, *tail = map(int, fields[4:])
    short, width, block = tail[:4], tail[4], tail[5:]
    check(n >= support > 0 and e >= n and least >= FACTORS[b] and root > 0,
          "bad graph summary")
    check(width == len(block) and width > 0, "obstruction length")
    closed(b, block, fields[1], fields[2])
    if b % 2:
        closed(b, FLIP[b], fields[1], fields[2])
        check(sum(FLIP[b]) % 2, "even parity switch")
    prior = next(r for r in data["weighted"] if r["base"] == b and r["steps_to_neutral"] == m)
    check((n, e, weighted, fields[1], fields[2]) ==
          (prior["vertices"], prior["edges"], prior["factor_thousandths"],
           prior["bits"], prior["carries"]), "weighted graph mismatch")
    examples = []
    outer = None
    for parity in (0, 1):
        _, rows = paired.frames(data["initial"], job, parity)
        x, core, y = rows[0][:3]
        shell = sums(b, x, y)
        check(outer is None or outer == shell, "different exterior")
        outer = shell
        stops = widths(b, fields[1], outer+block)
        check(2*(len(outer)+width) < len(x+core+y)+2*width, "marker overlaps center")
        examples.append(example(b, rows, block))
        if not small:
            # Large base-five words are also checked by direct strip arithmetic.
            depth = 2 if b == 5 else (4 if b <= 6 else 3)
            trial = [paired.literal_count(b, rows, i, images=True) for i in range(1, depth+1)]
            check(trial == short[:depth], "wrong image count")
    check(sum(r["input_length"] for r in examples) % 2 == 1, "parity coverage")
    return dict(base=b, growth=fields[1], carries=fields[2], steps_to_neutral=m,
                start_factor_thousandths=weighted, image_factor_thousandths=FACTORS[b],
                vertices=n, edges=e, max_unweighted_row=bound, iterations=steps, support=support,
                root_coordinate=root, floor_minimum_thousandths=least, short_images=short,
                outer=outer, obstruction=block, first_impossible_lengths=stops,
                parity_switch=FLIP.get(b), examples=examples)


def request(job):
    return paired.job_text((*job[:-1], FACTORS[job[0]]))


def data():
    prior = json.loads(paired.REPORT.read_bytes())
    check(prior["source_sha256"] == paired.digest(paired.SOURCE) and
          prior["verifier_sha256"] == paired.digest(Path(paired.__file__)), "stale weighted graph")
    return dict(initial=paired.read(), weighted=prior["rows"])


def run(bin_dir=None):
    d, rows = data(), []
    with executable(paired.SOURCE.stem, bin_dir=bin_dir) as exe:
        for job in paired.JOBS:
            _, phases = paired.frames(d["initial"], job)
            x, _, y = phases[0][:3]
            outer = sums(job[0], x, y)
            inputs = " ".join(map(str, [request(job), len(outer), *outer]))+"\n"
            line = subprocess.check_output([exe, "--roots"], input=inputs, text=True)
            result = verify(d, job, line)
            print("Checked", job[0], result["first_impossible_lengths"], result["obstruction"],
                  flush=True)
            rows.append(result)
    return dict(weighted_sha256=paired.digest(paired.REPORT),
                verifier_sha256=paired.digest(Path(__file__)), rows=rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin-dir", type=Path)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    store(REPORT, run(args.bin_dir), args.write)


if __name__ == "__main__":
    main()
