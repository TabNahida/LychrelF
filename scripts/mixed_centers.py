"""Disjoint strict orbits from freely mixed alternating centers."""
from __future__ import annotations

import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import (center_branches, center_powers, deep_centers, proof_replay,  # noqa: E402
                     short_cycles, switch_codes)
from scripts.return_seeds import check, fingerprint, step, store  # noqa: E402

REPORT = ROOT/"results/mixed_centers.json"
LEAN = ROOT/"results/mixed_centers_lean.json"
MODULES = (*switch_codes.MODULES, "MixedStep", "MixedRead", "MixedOrbits", "MixedCount")
KEYS = ["Mixed.Phase.length", "Mixed.Phase.Goes.step", "Mixed.strict", "Mixed.Marked.read",
        "Mixed.readNum", "Mixed.together", "Mixed.disjoint", "Mixed.many", "Mixed.count"]
WIDTHS = (200, 1000, 3000, 10000, 40000, 100000)


def inputs():
    data = defaultdict(list)
    for module in (short_cycles, center_powers, deep_centers, center_branches):
        for j, x in zip(module.JOBS, module.read(), strict=True):
            if j[1] == "01"*4:
                data[j[0]].append((j, x))
    return dict(sorted(data.items()))


def phases(group):
    """The second choice uses the same cycle four steps later, without padding."""
    choices = []
    for job, x in group:
        tab = switch_codes.rows(job, x)
        choices.extend((tab, tab[4:]+tab[:4]))
    clock = list(zip(*choices, strict=True))
    for phase in clock:
        layouts = {(r.b, r.left, r.right, r.high, len(r.core) % 2) for r in phase}
        check(len(layouts) == 1, "unaligned phase")
    check(all(len(r.core) % 2 == 0 for r in clock[0]), "short start")
    return clock


def markers(phase):
    """Smallest common number of digits on both sides needed for the index."""
    limit = min(len(r.core) for r in phase)
    depth = 1
    for r in phase:
        check(r.core and (r.core[0], r.core[-1]) != (r.high, r.low), "neutral")
    for a, b in combinations(phase, 2):
        j = next((i for i in range(limit) if a.core[i] != b.core[i]
                  or a.core[-1-i] != b.core[-1-i]), None)
        check(j is not None, "ambiguous centers")
        depth = max(depth, j+1)
    return depth


def encode(phase, code):
    """A code ends in a center index. Earlier entries are indices or None for a pad."""
    check(code and code[-1] is not None, "terminal")
    for i in code:
        check(i is None or 0 <= i < len(phase), "index")
    left, right = [], []
    flip = False
    for i in code[:-1]:
        r = phase[0 if i is None else i]
        x, y = r.blocks(i is not None)
        if flip:
            x, y = r.invert(x), r.invert(y)
        left.extend(x)
        right.extend(reversed(y))
        flip ^= i is not None
    r = phase[code[-1]]
    left.extend(r.invert(r.core) if flip else r.core)
    left.extend(reversed(right))
    return r.left+tuple(left)+r.right


def trace(clock, code):
    """Direct digit check across two full periods, including both changes of parity."""
    r = clock[0][0]
    x = encode(clock[0], code)
    for t in range(2*len(clock)):
        u = clock[t % len(clock)][0]
        field = clock[(t+1) % len(clock)]
        if len(u.core) > len(field[0].core):
            code = (None,)+code
        check(x != x[::-1], "palindrome")
        x = step(r.b, x)
        check(x == encode(field, code), "incorrect arithmetic")


def count(radii, n):
    """Coefficient of degree n, where a terminal of radius R costs R."""
    if n < 0:
        return 0
    terms = tuple((r, radii.count(r)) for r in sorted(set(radii)))
    table = []
    for k in range(n+1):
        number = table[-1] if k else 0
        for r, mult in terms:
            if k == r:
                number += mult
            if k > 2*r:
                number += mult*table[k-2*r-1]
        table.append(number)
    return table[-1]


def verify(b, group):
    clock = phases(group)
    start = clock[0]
    check(b == start[0].b, "base")
    w = len(start[0].left)
    d = markers(start)
    radii = tuple(len(r.core)//2 for r in start)
    trace(clock, (0, None, len(start)-1, 1))
    return dict(base=b, outside=w, radii=radii, marker=d, minimum=2*(w+min(radii)),
                center_digests=[fingerprint(r.core) for r in start],
                counts=[count(radii, width//2-w) for width in WIDTHS])


def census():
    return dict(widths=WIDTHS, examples=[verify(b, group) for b, group in inputs().items()])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = census()
    store(REPORT, data, args.write)
    print("Checked", len(data["examples"]), "families of compatible centers", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            replay = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, replay, args.write)
        print("Replayed", replay["declarations_checked"], "declarations in both kernels")


if __name__ == "__main__":
    main()
