"""One-step mergers from primitive decimal roots at every large width scale."""
from __future__ import annotations

import argparse
from itertools import product
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_bounds as db  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_roots.json"
EXAMPLES = ((196, 54, "01"), (1, 76, "111"), (4994, 102, "1010"),
            (196, 246, "00100111"), (196, 726, "0101"*4),
            (196, 2454, "0011"*8))


def add(word):
    return str(int(word)+int(word[::-1]))


def parent(word):
    """Solve the two possible input widths, without using the chosen pivot."""
    y = list(map(int, word))
    for growth in range(2):
        n = len(y)-growth
        if n == 0 or (growth and y[0] != 1):
            continue
        states = {(growth, 0)}
        for j in range(n//2):
            nxt = set()
            for high, low in states:
                for carry in range(2):
                    q = y[-1-j]+10*carry-low
                    inner = y[growth+j]+10*high-q
                    if int(j == 0) <= q <= 18 and inner in (0, 1):
                        nxt.add((inner, carry))
            states = nxt
            if not states:
                break
        for h, c in states:
            if n%2:
                q = y[growth+n//2]+10*h-c
                if 2*int(n == 1) <= q <= 18 and q%2 == 0:
                    return True
            elif h == c:
                return True
    return False


def local():
    tallies = [0, 0, 0]
    for a, b, c, h in product(range(19), range(19), range(2), range(2)):
        # Two-column numbers, read once in each direction.
        low = (a+10*b+c)%100
        high = (b+10*a+h)%100
        u = low%10+high//10
        v = low//10+high%10
        w = low//10+high//10
        same = a == b or (0 < a < 18 and 0 < b < 18)
        tallies[0] += 1
        if u == v and u in (0, 18):
            check(same, "level")
            tallies[1] += 1
        if w in (0, 18):
            check(same, "growth")
            tallies[2] += 1
    check(tallies == list(map(int, db.run("decimal_roots", "--local").split())), "columns")
    return tallies


def example(seed, scale, bits):
    k = len(bits)
    span = (k+3)**2+1
    check(scale >= 2*span+2 and len(str(seed)) <= scale-span, "scale")
    header, word = db.run("decimal_roots", seed, scale, bits).splitlines()
    t, n, pivot, *indices = map(int, header.split())
    check(0 <= t <= 5*scale and len(word) == n and scale-span <= n <= scale+2, "width")
    check(2 <= pivot < n//2 and len(indices) == k and sorted(set(indices)) == indices,
          "sample header")
    check(word.isascii() and word.isdigit() and word[0] != "0", "leading digit")
    x = str(seed)
    for _ in range(t):
        x = add(x)
    check(len(x) == n and add(x) == add(word), "one-step merger")
    check(word != word[::-1] and not parent(word), "not a primitive root")
    check(all(2 <= abs(int(word[pivot])-int(word[-1-i])) <= 8
              for i in (pivot, pivot-1)), "guarded pairs")
    for bit, i in zip(bits, indices, strict=True):
        check(2 <= i < n//2-1 and i not in (pivot, pivot-1), "position")
        q = int(x[i])+int(x[-1-i])
        check(0 < q < 18 and int(word[i]) == (min(9, q) if bit == "1" else max(0, q-9)),
              "bit not recoverable")
    return dict(seed=seed, scale=scale, steps=t, digits=n, bits=bits, pivot=pivot,
                positions=indices, root=word, reference=x, common_image=add(word))


def report():
    small = [example(196, 54, bits) for bits in ("00", "01", "10", "11")]
    check(len({r["root"] for r in small}) == 4 and len({r["common_image"] for r in small}) == 1,
          "four-way merger")
    return dict(columns=local(), examples=small+[example(*p) for p in EXAMPLES[1:]])


def proof(write=False):
    from scripts import proof_replay as pr
    modules = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits",
               "ColumnTape", "RunCertificate", "PowerBases", "PowerAncestors", "PowerCount",
               "EvenEntrance", "PositiveSteps", "DecimalStretches", "DecimalIntervals",
               "DecimalSupply", "DecimalSplits", "DecimalRoots")
    keys = ("wave", "conditional", "transfer", "many_roots", "blocked", "roots", "read",
            "prepare", "reserve", "harvest", "gap", "shifted", "level")
    with TemporaryDirectory() as tmp:
        report = pr.verify(Path(tmp), modules, ["DecimalRoots."+k for k in keys])
    report["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                        for m in modules}
    store(ROOT/"results/decimal_roots_lean.json", report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = report()
    store(REPORT, data, args.write)
    print("Checked", data["columns"][0], "local inputs and", len(data["examples"]), "mergers")
    if args.lean:
        proof(args.write)


if __name__ == "__main__":
    main()
