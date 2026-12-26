"""Classify long decimal end agreements and check exact positive witnesses."""
import argparse
from hashlib import sha256
from math import lcm
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from lychrelf.paired import center_scan, exterior_steps, modes, neutral as steady  # noqa: E402

# Initial outer words, two repeated blocks (all in written order) and
# the terminal high and low entries before each addition. Zeros matter.
WITNESSES = {
    "01010101": (
        "175023552996784791451961052017489488598", "47324824481207453598",
        "38063437022845283148", "380677509372024916914420848759034531067",
        (-1, 4, -1, 1, 0, 1, 0, 3), "10101001"),
    "00010000111": (
        "10507560444570921794067230939", "9", "0", "00391316713882191754439558050",
        (-1, -1, 0, 9, -1, -1, 0, 0, 9, -1, 9), "00110011101"),
    "000100010001": (
        "1055418022818707412030224351348491", "540568482",
        "518585505", "6084853152522021205797819219715550",
        (-1, 0, 0, 5, -1, 0, 0, 4, -1, 0, -1, 5), "011001001011"),
}
GAPS = {11: (7, "02"), 22: (2, "000713"), 33: (0, "755857808859658")}
LIMIT = 33
RING = (32, 16)


def push(high, low, growth, a, d):
    """Solve the two exterior coefficient identities for the next two ends."""
    size = len(high)
    check(size == len(low) and high[0] != "0", "noncanonical exterior")
    u, r = divmod(int(high)+int(low[::-1])-a, 10**growth)
    v = int(low)+int(high[::-1])-d*10**size
    check(r == 0 and 10**(size-1) <= u < 10**size and 0 <= v < 10**size,
          "invalid exterior transition")
    return str(u), str(v).zfill(size)


def parts(row, k):
    y, u, v, x = row
    return y+u*k, v*k+x


def phases(bits, data):
    y, u, v, x, high, low = data
    rows = []
    for i, overflow in enumerate(bits):
        check(len(u) == len(v) > 0 and y != x[::-1], "block or mismatch")
        rows.append((y, u, v, x))
        a, d = high[i], int(low[i])
        if len(bits) != 11:
            # These two boundary blocks force the high carry for
            # every choice of the digits between them.
            h, r = divmod(int(u)+int(v[::-1]), 10**len(u))
            check(r != 10**len(u)-1 and 0 <= h+a < 10**int(overflow), "free center")
        hy, lx = push(y+u, v+x, int(overflow), a, d)
        y, x = push(y, x, int(overflow), a, d)
        check(hy.startswith(y) and lx.endswith(x), "affine coefficient mismatch")
        u, v = hy[len(y):], lx[:-len(x)]
    check((y, u, v, x) == rows[0], "exterior not closed")
    return rows


def middle(bits, steps, start, gap):
    a, d = WITNESSES[bits][4:]
    for j in range(steps):
        i = (j+start) % len(bits)
        v = int(gap)+int(gap[::-1])+a[i]*10**len(gap)+int(d[i])
        width = len(gap)+int(bits[i])
        check(0 <= v < 10**width, "middle out of range")
        gap = str(v).zfill(width)
    return gap


def test_integer(bits, rows, start, steps, k, gap):
    # Independent decimal addition with no cut entries.
    high, low = parts(rows[start], k)
    word = high+gap+low
    for j in range(steps):
        pos = (start+j) % len(bits)
        check(word != word[::-1], "palindrome in witness")
        nxt = str(int(word)+int(word[::-1]))
        check(len(nxt) == len(word)+int(bits[pos]), "growth sequence")
        word = nxt
    kept = k if len(bits) == 11 else k-steps
    y, x = parts(rows[start], kept)
    check(word.startswith(y) and word.endswith(x), "literal agreement")
    if len(bits) == 11:
        check(word == y+middle(bits, steps, start, gap)+x, "literal middle")


def witnesses():
    result = []
    for bits, data in WITNESSES.items():
        rows = phases(bits, data)
        entries = []
        if len(bits) == 11:
            for steps, (start, gap) in GAPS.items():
                final = middle(bits, steps, start, gap)
                for k in (0, 1, 2, 500):
                    test_integer(bits, rows, start, steps, k, gap)
                entries.append(dict(steps=steps, phase=start, gap=gap, final_gap=final))
        else:
            for start in range(len(bits)):
                for gap in ("", "0", "9989", "12300000000321"):
                    t = (LIMIT//len(bits))*len(bits)
                    test_integer(bits, rows, start, t, t+25, gap)
        result.append(dict(schedule=bits, anchor_width=len(rows[0][0]), block_width=len(rows[0][1]),
                           free_middle=len(bits) != 11, gaps=entries, rows=[
                               dict(outer_high=y, block_high=u, block_low=v, outer_low=x,
                                    a=data[4][i], d=int(data[5][i]))
                               for i, (y, u, v, x) in enumerate(rows)]))
    return result


def sharp():
    word = (ROOT/"results/decimal_434.txt").read_text().strip()
    check(word.isascii() and word.isdigit() and len(word) == 873 and word[0] != "0",
          "wrong seed")
    x = word
    bits = ""
    for _ in range(29):
        y = str(int(x)+int(x[::-1]))
        bits += str(len(y)-len(x))
        x = y
    check(x[:434] == word[:434] and x[-434:] == word[-434:] and
          word[434:-434] == "00351" and x[434:-434] == "311219610602211" and
          int(x[434])+int(x[-435]) != int(word[434])+int(word[-435]), "sharpness witness")
    return dict(steps=29, schedule=bits, initial_width=len(word), final_width=len(x),
                ends=434, seed_sha256=sha256(word.encode()).hexdigest(),
                before=word[434:-434], after=x[434:-434])


def canonical(bits, c=""):
    check(not c or len(bits) == len(c), "carry size")
    check(bits and set(bits+c) <= {"0", "1"}, "nonbinary pattern")
    return min((bits[i:]+bits[:i], z[i:]+z[:i])
               for i in range(len(bits)) for z in (c, c.translate(str.maketrans("01", "10"))))


def calls(stem, data, bin_dir):
    with executable(stem, bin_dir=bin_dir, openmp="ends" in stem) as program:
        proc = subprocess.run([program], check=True, input=data, text=True, stdout=subprocess.PIPE)
    return proc.stdout


def parse(text, cases):
    rows, cyclic, neutral = {}, set(), set()
    for line in text.splitlines():
        tag, *xs = line.split()
        if tag == "R" and len(xs) == 1:
            cyclic.add(canonical(*xs)[0])
        elif tag == "N" and len(xs) == 2:
            neutral.add(canonical(*xs))
        else:
            check(tag == "E" and len(xs) == 6, "unrecognized result")
            p, g, n, height, visits, hits = map(int, xs)
            check(min(n, height, visits, hits) >= 0 and (p, g) not in rows, "bad counters")
            rows[p, g] = (n, height, visits, hits)
    check(list(rows) == cases, "period or growth coverage")
    return rows, cyclic, neutral


def centers(entries, bin_dir):
    queries = [(w, z, odd) for w, z in sorted(entries, key=lambda t: (len(t[0]), t))
               if w.count("1") % 2 == 0 for odd in (0, 1)]
    data = "".join(f"C 10 {w} {z} {odd} 0\n" for w, z, odd in queries)
    primary = calls("paired_periods", data, bin_dir).splitlines()
    # The older independent executable has a 30-phase array. Use
    # ordinary Python column enumeration for the larger time cycle.
    short = "".join(f"C 10 {w} {z} {odd} 0\n" for w, z, odd in queries if len(w) <= 30)
    audit = iter(calls("audit_paired_periods", short, bin_dir).splitlines())
    result = []
    for (w, z, odd), a in zip(queries, primary, strict=True):
        row = a.split()
        check(row[:6] == ["C", "10", w, z, str(odd), "0"], "center header")
        levels, caps = list(map(int, row[9::2])), list(map(int, row[10::2]))
        check(levels[0] == 1 and len(levels) == len(caps) and not any(caps), "cap")
        if len(w) <= 30:
            check(row[:5]+row[6:7]+row[9:] == next(audit).split(), "center disagreement")
        else:
            other = center_scan(10, w, z, odd, limit=500000)
            check(not other["caps"] and other["levels"] == levels and other["edges"] == int(row[6]),
                  "independent center disagreement")
        result.append(dict(schedule=w, carries=z, odd=odd, edges=int(row[6]), levels=levels))
    check(next(audit, None) is None, "extra audit row")
    return result


def seam(bits, carries, j):
    """The only cycle may be the unique neutral loop at the root."""
    pattern = modes(bits).replace("H", "L", j)
    start = steady(10, pattern, carries)
    frontier = [start]
    seen, levels = {start}, []
    loops = 0
    while frontier:
        levels.append(len(frontier))
        following = []
        for v in frontier:
            for w in exterior_steps(10, pattern, v):
                if v == w == start:
                    loops += 1
                    continue
                check(w not in seen and len(seen) < 1000000, "seam collision or limit")
                seen.add(w)
                following.append(w)
        frontier = following
    check(loops == 1, "missing or ambiguous loop")
    return dict(schedule=bits, carries=carries, slope=j, levels=levels,
                vertices=len(seen), longest=len(levels)-1)


def layers(entries, bin_dir):
    queries = [(w, c, j) for w, c in sorted(entries, key=lambda t: (len(t[0]), t))
               for j in range(1, (w.count("1")+1)//2)]
    data = "".join(f"{w} {z} {j}\n" for w, z, j in queries)
    rows = calls("decimal_layers", data, bin_dir).splitlines()
    result = []
    for args, line in zip(queries, rows, strict=True):
        found = seam(*args)
        check(line.split() == [args[0], str(args[2]), str(found["vertices"]), str(found["longest"])],
              "seam disagreement")
        result.append(found)
    return result


def cases_to(n):
    return [(p, g) for p in range(2, n+1) for g in range((p+3)//4, p//2+1)]


def compare(primary, audit, cases, rings):
    forward, cyclic, neutral = parse(primary, cases)
    reverse, cyc2, neu2 = parse(audit, cases)
    wanted = {canonical(w*k)[0] for w in WITNESSES for k in range(1, LIMIT//len(w)+1)}
    check(cyclic == cyc2 and neutral == neu2, "recurrent cut classes")
    p, g = RING
    length = max(g, *(lcm(a, b) for a in range(1, g) for b in range(1, g-a+1)))
    bits = "01"*g
    check(len(rings) == 2 and all(x.split() == [bits, "2", str(length), "0"] for x in rings),
          "alternating exterior")
    cyclic.add(bits)
    check(cyclic == wanted, "unaccounted schedule")
    out = []
    for p, g in cases:
        n, h, v, grey = forward[p, g]
        m, d, q, seen = reverse[p, g]
        check(n == m and abs(h-d) <= 1, "endpoint counts or retained depths")
        out.append(dict(period=p, growth=g, schedules=n, dfs_depth=h, bfs_depth=d,
                        dfs_visits=v, bfs_visits=q, back_edges=grey, repeated=seen))
    check(max(t["bfs_depth"] for t in out) == 433, "upper bound")
    out.append(dict(period=RING[0], growth=RING[1], schedules=1, initial_cuts=2,
                    maximum_radial_period=length, admissible_circuits=0))
    out.sort(key=lambda t: (t["period"], t["growth"]))
    check([(t["period"], t["growth"]) for t in out] == cases_to(LIMIT), "omitted case")
    return out, sorted(cyclic, key=lambda s: (len(s), s)), neutral


def assemble(primary, audit, rings, bin_dir):
    cases = [pair for pair in cases_to(LIMIT) if pair != RING]
    table, cycles, neutral = compare(primary, audit, cases, rings)
    return dict(through=LIMIT, minimum_agreement=435, schedules=sum(x["schedules"] for x in table),
                exceptional_steps=sorted({len(w) for w in cycles}), cyclic_schedules=cycles,
                paired_centers=centers(neutral, bin_dir), seams=layers(neutral, bin_dir), extremal=sharp(),
                witnesses=witnesses(), rows=table)


def report(bin_dir):
    tasks = "".join(f"{p} {g}\n" for p, g in cases_to(LIMIT) if (p, g) != RING)
    primary = calls("decimal_ends", tasks, bin_dir)
    audit = calls("audit_decimal_ends", tasks, bin_dir)
    rings = []
    env = dict(os.environ)
    env.setdefault("OMP_NUM_THREADS", "4")
    for stem in ("decimal_ring", "audit_decimal_ring"):
        with executable(stem, bin_dir=bin_dir, openmp=True) as program:
            rings.append(subprocess.check_output([program, str(RING[0])], text=True, env=env))
    return assemble(primary, audit, rings, bin_dir)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = report(args.bin_dir)
    store(ROOT/"results/decimal_ends.json", data, args.write)
    print(data["schedules"], "schedules in both searches, exceptional steps", data["exceptional_steps"])
