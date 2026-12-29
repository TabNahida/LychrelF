"""Sharp reconstruction from decimal carry histories. See docs/decimal-strip.md."""
from __future__ import annotations

import argparse
from pathlib import Path
import json
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_strip.json"
LEAN = ROOT/"results/decimal_strip_lean.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits",
    "MiddleFlat", "MiddleGrowth", "RunCertificate", "EndAgreement", "HexLiteral",
    "OrbitLiteral", "StripStep", "StripChain", "StripMerge", "StripDigits",
    "DecimalStrip", "StripCover", "StripRead", "StripOrbit", "DecimalGrid",
)
KEYS = tuple("DecimalStrip."+name for name in (
    "forever", "second", "first", "hidden", "grid_eight", "grid_five", "nine", "six",
    "eight", "five", "orbit_nine", "orbit_six", "at406", "at260", "closed", "middle",
    "two_gains", "between", "merger", "prior", "forced", "gain_input", "gain_output",
    "ordinary_input", "ordinary_output", "deterministic", "true_move", "exposed",
    "twice", "next_gain", "Fast.log_eq", "Fast.first_eq", "Fast.size_eq",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)



ENGINE = ROOT/"build/native/decimal_strip"
LIMIT = 5000
PATTERNS = ("10000", "00010000")


def step(x):
    return x+int(str(x)[::-1])


def orbit(x, n):
    for _ in range(n):
        x = step(x)
    return x


def pair(x, i):
    s = str(x)
    return int(s[i])+int(s[-1-i])


def reading(x, sites):
    """Compute cuts from the values of whole prefixes and suffixes."""
    y = step(x)
    s, r, t = str(x), str(x)[::-1], str(y)
    d = 10**(len(t)-len(s))
    cuts = []
    for i in sites:
        if i == 0:
            cuts.append((0, 0))
            continue
        check(0 < i <= len(s), "cut outside input")
        a = int(s[:i])+int(r[:i])-d*int(t[:i])
        c = (int(s[-i:])+int(r[-i:]))//10**i
        check(-1 <= a < d and c <= 1, "cut range")
        cuts.append((a, c))
    return y, (d, tuple(cuts))


def history(x, sites, n):
    out = []
    for _ in range(n):
        x, obs = reading(x, sites)
        out.append(obs)
    return tuple(out)


def even(w):
    check(w >= 2, "short input")
    return tuple(range(0, 2*((w+3)//4)+1, 2))


def first_hit(x, n):
    for j in range(1, n+1):
        x = step(x)
        if str(x)[::-1] == str(x):
            return j
    return None


def example(x, y, j, n):
    """j=None reads the entire grid. Otherwise compare one two-column interval."""
    w = len(str(x))
    check(len(str(y)) == w and x != y, "different widths or equal inputs")
    sites = even(w) if j is None else (j, j+2)
    u, v = history(x, sites, n+1), history(y, sites, n+1)
    check(u[:n] == v[:n] and u[n] != v[n], "not a sharp example")
    growth = "".join(str(int(t == 10)) for t, _ in u[:n])
    check(n != 5 or growth.startswith("1"), "missing initial growth")
    out = dict(x=x, y=y, columns=list(sites), shared_steps=n, growth=growth)
    if j is None:
        out["second"] = [orbit(z, 2) for z in (x, y)]
        check(len(set(out["second"])) == 2, "second images agree")
    else:
        out["first_pairs"] = [[pair(step(z), k) for k in sites2(j)] for z in (x, y)]
        check(out["first_pairs"][0] != out["first_pairs"][1], "no hidden difference")
    return out


def sites2(j):
    return j, j+1


def examples():
    local = [example(9060001, 9160001, 1, 5), example(1555000, 1655000, 1, 8),
             example(9167001, 9267001, 1, 5)]
    hits = [first_hit(local[-1][s], 42) for s in ("x", "y")]
    check(hits == [42, 13], "unexpected first palindrome")
    grid = [example(99290001, 99390001, None, 5), example(15030000, 15130000, None, 8)]
    hidden = [901000001, 909000101]
    check(step(hidden[0]) != step(hidden[1]) and
          {orbit(z, 2) for z in hidden} == {1111001111} and
          len({history(z, even(9), 9) for z in hidden}) == 1, "merger witness")
    actual = []
    for t, j, delta, n in ((260, 22, 10**92, 5), (406, 83, -10**97, 8)):
        x = orbit(196, t)
        row = example(x, x+delta, j, n)
        actual.append(dict(time=t, depth=j, delta=delta, **row))
    return dict(local=local, palindrome_times=hits, grid=grid, hidden=hidden, orbit196=actual)


def alternatives(x, j, n):
    """Try every legal replacement with integer additions, starting at one site."""
    word = str(x)
    check(0 <= j and 2*j+4 <= len(word), "overlap")
    src = history(x, (j, j+2), n)
    sums = [[pair(orbit(x, k), i) for i in sites2(j)] for k in range(1, n+1)]
    for u in range(int(j == 0), 19):
        for v in range(19):
            w = list(word)
            for i, q in zip(sites2(j), (u, v)):
                w[i], w[-1-i] = str(min(q, 9)), str(max(0, q-9))
            z = int("".join(w))
            for row, expect in zip(src, sums):
                z, obs = reading(z, (j, j+2))
                if obs != row or expect == [pair(z, i) for i in sites2(j)]:
                    break
            else:
                yield [u, v]


def scan(data):
    result = subprocess.run([ENGINE, "--survey", str(LIMIT)], check=True, text=True,
                            stdout=subprocess.PIPE).stdout.splitlines()
    check(len(result) == 4, "unexpected survey size")
    rows = []
    for row, pattern, first, total in zip(data["orbit196"], PATTERNS, result[:2], result[2:],
                                          strict=True):
        kind, tag, *cols = first.split()
        t, j, q, r, u, v = map(int, cols)
        check((kind, tag, t, j) == ("first", pattern, row["time"], row["depth"]), "first hit")
        check([q, r] == [pair(row["x"], i) for i in sites2(j)] and
              [u, v] == [pair(row["y"], i) for i in sites2(j)], "wrong replacement")
        kind, tag, *cols = total.split()
        check((kind, tag) == ("total", pattern), "survey format")
        windows, positions, sites, count, units = map(int, cols)
        check(0 < windows <= LIMIT and 0 < sites <= positions and
              max(sites, units) <= count, "survey totals")
        rows.append(dict(pattern=pattern, windows=windows, positions=positions, ambiguous=sites,
                         alternatives=count, unit_changes=units))
    return rows


def report(native=False):
    data = examples()
    data["starts"] = LIMIT
    data["survey"] = scan(data) if native else json.loads(REPORT.read_text())["survey"]
    for row, totals in zip(data["orbit196"], data["survey"], strict=True):
        j, n = row["depth"], row["shared_steps"]
        check(totals["pattern"] == row["growth"] and
              [pair(row["y"], i) for i in sites2(j)] in alternatives(row["x"], j, n),
              "failed integer reconstruction")
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", action="store_true")
    p.add_argument("--native", action="store_true", help="regenerate the full 196 survey")
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    data = report(args.native or args.write)
    store(REPORT, data, args.write)
    print("Checked the examples, including both 196 replacements.")
    if args.native or args.write:
        print("Surveyed", LIMIT, "times on the orbit of 196.")
    if args.lean:
        with TemporaryDirectory() as tmp:
            replay(args.write, Path(tmp))


if __name__ == "__main__":
    main()
