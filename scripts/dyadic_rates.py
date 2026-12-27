"""Integer checks of the two-pair digit-growth thresholds and their sharp cases."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import proof_replay, verify_growth_means as means  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ROOT = proof_replay.ROOT
MODULES = ("CodedLychrel", "EndpointGrowth", "DyadicGap", "DyadicGain", "DyadicHalf",
           "DyadicRate", "DyadicEdges", "DyadicCycles")
KEYS = ["DyadicGap." + key for key in (
    "Local.classification", "length_growth", "all_positive", "Local.cycle_bound",
    "Local.lowerCycle", "Local.oneCycle", "Local.twoCycle", "Local.threeCycle",
    "Local.middleCycle", "Local.rectangle", "Run.topHalf", "Zone.saving",
    "HalfZone.saving", "LastZone.saving")]
LEAN = ROOT/"results/dyadic_rates_lean.json"
REPORT = ROOT/"results/dyadic_rates.json"


def price(b):
    """Twice the proved upper bound on the mean time per added digit."""
    check(b >= 64, "base too small for the theorem")
    width = b.bit_length()
    P = 1 << width
    d = P-b
    if d > P//4 or d in (1, 3):
        return 2*width
    if d in (2, P//8+3):
        return 2*width-1
    return 2*width-2


def witness(b):
    """Return (start, incoming carries) where a full step cannot be saved."""
    width = b.bit_length()
    if price(b) == 2*width-2:
        return None
    P = 1 << width
    M = P//2
    d = P-b

    def bits(x, n):
        check(0 <= x < 1 << n, "carry word")
        return f"{x:0{n}b}"

    if d > P//4:
        q, h = (0, b-1) if b == M else divmod(2*b*(b-M)-1, M-1)
        return (1, q), bits(h, width-1)+"0"
    if d == 1:
        return (2, 1), bits(M-2, width-1)+"0"
    if d == 3:
        return (1, b-1), "1"*(width-3)+"010"
    if d == 2:
        return (2, 1), bits(M-6, width-1)+"0"+"1"*(width-2)+"0"
    check(d == P//8+3, "distance")
    front = "10"+bits(P//32-4, width-3)+"0"
    back = "10"+"1"*(width-6)+"010"
    return (1, b-1), front+back


def read_cycle(b, start, carries):
    """Use high and low two-digit blocks, without the gap formulas."""
    s, q = start
    growth = []
    for bit in carries:
        check(1 <= s <= 2*b-2 and 0 <= q <= 2*b-2 and bit in "01", "invalid edge")
        high = b*s+q+int(bit)
        low = (s+b*q) % (b*b)
        added = high >= b*b
        if added:
            high //= b
        s, q = high//b+low % b, high % b+low//b
        growth.append(str(int(added)))
    check((s, q) == start, "cycle did not close")
    return "".join(growth)


def sharp(b):
    w = witness(b)
    if w is None:
        return False
    period = b.bit_length()
    growth = read_cycle(b, *w)
    check(growth == "0"*(period-1)+"1"+("0"*(period-2)+"1")*(price(b) % 2),
          "wrong lengths")
    check(2*len(growth) == price(b)*growth.count("1"), "witness mean")
    return True


def compare(b, mean):
    """Independently computed *minimum growth* against both equivalences."""
    check(mean > 0, "no growth")
    cost = 2/mean
    k = price(b)
    check(cost <= k, "lower bound contradicted")
    if sharp(b):
        check(cost == k, "witness disagrees with graph")
    return str(b.bit_length() - cost/2)


def census(native):
    out = []
    for width in (7, 8):
        savings = Counter()
        vertices = edges = 0
        for b in range(1 << (width-1), 1 << width):
            result = means.replay(native/"growth_means", (b, 2))
            layer = result["layers"][-1]
            vertices += layer["vertices"]
            edges += layer["edges"]
            savings[compare(b, Fraction(result["lower"]["mean"]))] += 1
        out.append(dict(width=width, vertices=vertices, edges=edges,
                        savings=dict(sorted(savings.items()))))
        print(out[-1], flush=True)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.write and not (args.search or args.lean):
        ap.error("--write requires --search or --lean")
    for width in range(7, 15):
        P = 1 << width
        check(sum(sharp(b) for b in range(P//2, P)) == P//4+4, "sharp case count")
    print("Verified all sharp cycles in bases 64 through 16383", flush=True)
    if args.search:
        store(REPORT, census(args.native), args.write)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)


if __name__ == "__main__":
    main()
