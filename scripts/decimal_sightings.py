"""A 51-step exception to the decimal 28-pair palindrome test.

Verify the saved CUDA frontiers, the unfiltered last two layers and every
shortest witness. Search engines are optional for replay. See docs/decimal-51.md.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_exterior as e, decimal_palindrome as dp  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.seven_exterior import native  # noqa: E402

DATA = ROOT/"results/decimal_51.txt"
REPORT = ROOT/"results/decimal_51.json"
MARKED = "000111000100001110001000011100010001100011000100010"
THROUGH = 60
DEPTH = 28
EVEN = sum(1 << q for q in range(0, 19, 2))


def bits(m):
    while m:
        yield (m & -m).bit_length()-1
        m &= m-1


def arcs(u):
    """The extra 26 labels a step whose output must have equal digits."""
    mode, a, c = e.letter(u % 26)
    for q, rows in e.paired.local(10, mode, (a, c)).items():
        for r, (b, g), h, l in rows:
            if u < 26 or h == l:
                yield q, r, e.pack(mode, b, g)+26*(u >= 26)


EDGES = [tuple(arcs(i)) for i in range(52)]


@cache
def back(u, mask):
    z = 0
    for q, r, _ in EDGES[u]:
        if (mask >> r) & 1:
            z |= 1 << q
    return z


@cache
def advances(u, active):
    reverse = [[] for _ in range(19)]
    m = 0
    for q, r, v in EDGES[u]:
        if active >> q & 1:
            reverse[r].append((q, v))
            m |= 1 << r
    return reverse, m


def allowed(row, pal, n):
    """Can we append n open rows? Use zero-padded columns, even at overlaps.

    The first sum must be even for a palindrome at time zero. A positive
    mark is encoded in the row, so all new rows inherit the same position.
    """
    start = EVEN if pal else e.SUMS
    dest = start
    links = []
    for u in row:
        choices, dest = advances(u, dest)
        if not dest:
            return False
        links.append(choices)
    if n == 1:
        return True
    child = bytearray(len(row))

    def extend(i, end, live):
        if i < 0:
            return bool(live & start) and (n == 2 or allowed(bytes(child), pal, n-1))
        for q, v in links[i][end]:
            m = back(v, live)
            if m:
                child[i] = v
                if extend(i-1, q, m):
                    return True
        return False

    return any(extend(len(row)-1, q, e.SUMS) for q in bits(dest))


def opened(row, j, n):
    coded = bytearray(row)
    if j:
        coded[j-1] += 26
    return allowed(bytes(coded), j == 0, n)


def label(row):
    return ("".join(str(int(u >= 4)) for u in row),
            "".join(chr(97+u-4*(u >= 4)) for u in row))


def parity(row, child):
    """Solve a closed row from the cuts on its two sides.

    With r = 10^gain, q' = (q+a)/r + q+b. The coefficient of q in
    a whole turn is strictly larger than 1, so the fixed point is unique.
    """
    m, t, scale = 0, 1, 1
    terms = []
    for u, j in zip(row, child, strict=True):
        mode, a, c = e.letter(u)
        new, h, k = e.letter(j)
        check(new == mode, "growth changed")
        r = 10 if mode == "H" else 1
        a, b = 10*a-h, c-10*k
        terms.append((a, b, r))
        m, t = (1+r)*m+(a+r*b)*t, t*r
        scale *= 1+r
    q, rem = divmod(m, t-scale)
    check(not rem, "nonintegral row")
    first, even = q, 0
    for i, (a, b, r) in enumerate(terms):
        even |= (1-q % 2) << i
        x, rem = divmod(q+a, r)
        y = q+b
        check(not rem and 0 <= x < 10 and 0 <= y < 10, "row digits")
        q = x+y
    check(q == first, "row not closed")
    return even


def parse(lines, p):
    roots = e.necklaces(p)
    counts, paths, widths = {}, [], []
    *body, last = lines
    for line in body:
        tag, *args = line.split()
        if tag == "F":
            a, b, m = args
            row = e.encode(a, b)
            check(len(row) == p and 0 < int(m) < 1 << p, "invalid marked cut")
            check(e.possible(row) & e.SUMS, "no lookahead")
            paths.append((row, int(m)))
        elif tag == "R":
            i, n = map(int, args)
            check(i not in counts, "duplicate gain count")
            counts[i] = n
        else:
            i, n = map(int, args)
            check(tag == "L" and i == len(widths)+1 and n > 0, "layer")
            widths.append(n)
    n, h = sum(roots.values()), len(widths)
    check(roots == counts and 1 <= h < DEPTH and widths[0] == n, "marked coverage")
    check((widths[-1] if h == DEPTH-1 else 0) == len(paths), "marked frontier size")
    check(last == f"D {p} {n} 0 {h} {sum(widths)} {len(paths)}", "marked totals")
    check(body[:len(paths)] == sorted(v for v in body if v.startswith("F ")), "frontier order")
    return paths, dict(steps=p, cycles=n, height=h, retained=sum(widths), paths=len(paths))


def scan(folder, cache_dir):
    chunks = []
    for p in range(48, THROUGH+1):
        runs = []
        for direction in range(2):
            print("CUDA", p, "inverse" if direction else "forward", flush=True)
            args = (str(p), str(DEPTH-1), str(direction), "8388608")
            lines = native(folder/"cuda_even", args, "", cache_dir).splitlines()
            lines = sorted(s for s in lines if s.startswith("F "))+[
                s for s in lines if not s.startswith("F ")]
            parse(lines, p)
            runs.append(lines)
        check(runs[0] == runs[1], "different marked frontier")
        chunks.extend(runs[0])
    return "\n".join(chunks)+"\n"


def expand(paths):
    raw = even = signs = 0
    further, viable = [], set()

    def child(v):
        nonlocal raw, even, signs
        raw += 1
        pulses = parity(row, v) & mark
        if not pulses:
            return
        even += 1
        for i in range(len(v)):
            u = v[i:]+v[:i]
            if e.possible(u) & e.SUMS:
                signs += 1
                if i == 0:
                    # A further closed row is possible only if it passes
                    # this test even at the original time origin.
                    further.append((v, pulses))
                for b in bits(pulses):
                    viable.add((u, (b-i) % len(u)))

    for row, mark in paths:
        e.rows(row, True, child)
    return dict(closed=raw, even=even, phases=signs, distinct=len(viable)), further, viable


def ending(paths):
    first, further, viable = expand(paths)
    second, _, extra = expand(further)
    # An arbitrary time origin has already been tried. No extension
    # assumptions about a palindrome are needed at the greater depth.
    check(not any(allowed(row, False, 2) for row, _ in extra), "possible even phase at 29")
    candidates = []
    for row, b in viable:
        for j in ([b] if b else [0, len(row)]):
            if opened(row, j, 4):
                candidates.append((*label(row), j))
    return dict(at_28=first, at_29=second, marked=len(candidates)), sorted(candidates)


def audit(data):
    stream = iter(data.splitlines())
    stats, cases = [], []
    for p in range(48, THROUGH+1):
        group = []
        for line in stream:
            group.append(line)
            if line.startswith("D "):
                break
        paths, record = parse(group, p)
        counts, terms = ending(paths)
        record.update(counts)
        stats.append(record)
        cases.extend(terms)
        print("marked", p, len(paths), len(terms), flush=True)
    check(next(stream, None) is None, "trailing marked data")
    check(len(cases) == len(set(cases)) == 112 and
          all(s[j:]+s[:j] == MARKED for s, w, j in cases), "time origin")
    return stats, cases


def trace(cases, folder):
    wanted = sorted({w[j:]+w[:j] for s, w, j in cases})
    request = f"{MARKED} 28 {len(wanted)}\n"+"\n".join(wanted)+"\n"
    text = native(folder/"decimal_marked", (), request, None)
    *rows, sizes, last = text.splitlines()
    check(sizes.startswith("L ") and last.startswith("D "), "trace format")
    n, work = map(int, last.split()[1:])
    check(n == len(rows) and work > 0, "trace census")
    words = {}
    for line in rows:
        tag, w, half, same = line.split()
        check(tag == "F" and w not in words and same == "1", "ambiguous or unequal arrival")
        words[w] = half
    check(sorted(words) == wanted, "missing path to a marked cut")
    return dict(layers=list(map(int, sizes.split()[1:])), work=work, words=words)


def pairs(cases, record):
    check(len(record["layers"]) == 29 and record["layers"][-1] == 124301, "marked replay")
    words = record["words"]
    check(set(words) == {w[j:]+w[:j] for s, w, j in cases}, "covered marks")
    for s, w, j in cases:
        h = words[w[j:]+w[:j]]
        check(len(h) == 28 and h.isascii() and h.isdigit() and h[0] != "0", "half sums")
        # Starting at the palindrome, the cut fixes the high and low
        # words of every next phase. Check the closure arithmetically.
        a, b = dp.outer(s, dp.unpack(s, w), h, j)
        yield a, b


def overlaps(cases, outside, depth=28):
    tested, distinct = 0, set()
    for (s, _, j), (a, b) in zip(cases, outside, strict=True):
        q = dp.sums(a, b)
        for k in range(depth):
            tail = q[k:]
            if tail != tail[::-1] or len(tail) % 2 and tail[len(tail)//2] % 2:
                continue
            # One representative suffices from the first addition on.
            # For a mark at zero each sum is even, so this split is equal.
            n = depth+k
            left = "".join(str((u+1)//2) for u in q[:n//2])
            right = "".join(str(u//2) for u in reversed(q[:n//2]))
            x = left+(str(q[n//2]//2) if n % 2 else "")+right
            check(len(x) == n and x[0] != "0" and dp.sums(x[:depth], x[-depth:]) == q,
                  "overlap profile")
            seq = dp.iterate(x, len(s))
            check(seq[j] != seq[j][::-1] or dp.sums(seq[-1][:depth], seq[-1][-depth:]) != q,
                  "overlapping solution")
            tested += 1
            distinct.add((j, x))
    return dict(overlaps=tested, distinct=len(distinct))


def trials(j, n):
    return (10 if j == 0 else 19)**(n//2)*10**(n % 2)


def decode(word, j, n):
    q = [] if word == "-" else [ord(a)-97 for a in word]
    check(len(q) == (n+1)//2 and all(0 <= i <= 18 for i in q), "middle length")
    key = 0
    for i in reversed(range(len(q))):
        if j == 0 or 2*i == n-1:
            check(q[i] % 2 == 0, "odd single or palindromic digit sum")
            key = 10*key+q[i]//2
        else:
            key = 19*key+q[i]
    return q, key


def middles(cases, folder, cuda):
    """CPU enumerates every hit. GPU returns the count and first mixed-radix index."""
    request = "".join(f"{s} {w} {j} {n}\n" for s, w, j in cases for n in range(13))
    cpu = native(folder/"decimal_middle", (), request, None).splitlines()
    gpu = native(folder/"cuda_middle", (), request, None).splitlines() if cuda else []
    check(len(cpu) == len(cases)*13 and (not cuda or len(gpu) == len(cpu)), "middle records")
    hits = []
    for i, line in enumerate(cpu):
        case, n = divmod(i, 13)
        j = cases[case][2]
        width, m, k, *words = line.split()
        check(int(width) == n and int(m) == trials(j, n) and int(k) == len(words)
              and words == sorted(set(words)), "CPU hits")
        if cuda:
            low = min((decode(u, j, n)[1] for u in words), default=-1)
            check(gpu[i] == f"{n} {m} {k} {low}", "GPU middle count or minimum")
        if words:
            hits.append([case, n, words])
    return hits


def population(cases, outside, hits, depth=28, period=51, expected=None):
    """Count disjoint profiles once, including all admissible digit splits."""
    if expected is None:
        expected = {(67, 12): 87, (67, 13): 53, (67, 14): 24, (68, 34): 2, (67, 34): 1}
    profiles = set()
    trajectories = defaultdict(list)
    marks = Counter()
    totals = {}
    for case, n, words in hits:
        check(0 <= case < len(cases) and (2*depth+n, cases[case][2]) in expected and words, "unexpected hit")
        s, w, j = cases[case]
        check(0 < j < period, "expected an interior visit")
        a, b = outside[case]
        for word in words:
            q, _ = decode(word, j, n)
            high, low, digits = dp.least_and_count(q[:n//2], False)
            z = str(q[-1]//2) if n % 2 else ""
            x = a+high+z+low+b
            d = len(x)//2
            whole = dp.sums(x[:d], x[-d:])
            profile = tuple(whole), z
            check(profile not in profiles and any(u % 2 for u in whole), "split or mark")
            profiles.add(profile)
            left, right, sums = dp.least_and_count(whole, True)
            y = left+z+right
            seq = dp.iterate(x, period)
            check([t for t, v in enumerate(seq) if v == v[::-1]] == [j], "palindrome visit")
            check(dp.iterate(y, 1)[1] == seq[1], "first image")
            check(seq[-1][:depth] == a and seq[-1][-depth:] == b and
                  int(x[depth])+int(x[-depth-1]) != int(seq[-1][depth])+int(seq[-1][-depth-1]), "digit return")
            check("".join(str(len(t)-len(v)) for v, t in zip(seq, seq[1:])) == s, "schedule")
            # Verify every cut offset independently using both outer blocks.
            for u, v, bit, (offset, carry) in zip(seq[:-1], seq[1:], s, dp.unpack(s, w), strict=True):
                check(int(u[:depth])+int(u[-depth:][::-1]) == 10**int(bit)*int(v[:depth])+offset and
                      int(u[-depth:])+int(u[:depth][::-1]) == int(v[-depth:])+carry*10**depth,
                      "boundary equation")
            size = len(x)
            trajectories[size].append((seq[1], seq[j], seq[-1]))
            marks[size, j] += 1
            group = totals.setdefault((size, j), dict(digits=0, sums=0, least_digits=x, least_sums=y))
            group["digits"] += digits
            group["sums"] += sums
            group["least_digits"] = min(group["least_digits"], x)
            group["least_sums"] = min(group["least_sums"], y)
    check(marks == expected, "unexpected distribution")
    counts = []
    for size in sorted({k[0] for k in marks}):
        groups = [dict(mark=j, profiles=marks[m, j], **totals[m, j])
                  for m, j in sorted(totals) if m == size]
        distinct = [len(set(v[i] for v in trajectories[size])) for i in range(3)]
        counts.append(dict(width=size, profiles=len(trajectories[size]),
                           digits=sum(g["digits"] for g in groups), sums=sum(g["sums"] for g in groups),
                           least_digits=min(g["least_digits"] for g in groups),
                           least_sums=min(g["least_sums"] for g in groups),
                           first_images=distinct[0], palindromes=distinct[1], final_images=distinct[2],
                           by_mark=groups))
    return counts


WIDTHS = ROOT / "results/decimal_51_widths.txt"
LEAN = ROOT / "formal/DecimalReturn51Table.lean"
PROOF = ROOT / "results/decimal_51_lean.json"


def examples():
    for n, line in zip(range(67, 152), WIDTHS.read_text().splitlines(), strict=True):
        size, pos, x = line.split()
        j = 34 if n == 68 else 12
        check((size, pos) == (str(n), str(j)) and len(x) == n and x[0] != "0"
              and x.isascii() and x.isdigit(), "width or visit")
        orbit = dp.iterate(x, 51)
        y = orbit[-1]
        check([t for t, v in enumerate(orbit) if v == v[::-1]] == [j], "palindrome")
        check((x[:28], x[-28:]) == (y[:28], y[-28:]) and len(y) == n+18, "literal return")
        check([len(z)-len(v) for z, v in zip(orbit[1:], orbit)] ==
              list(map(int, MARKED[-j:]+MARKED[:-j])), "rotated schedule")
        yield n, j, orbit


def width_example(n):
    if n < 67:
        raise ValueError("at least 67 digits required")
    if n < 152:
        return next(seq[0] for length, _, seq in examples() if n == length)
    x = next(examples())[2][0]
    return x+"0"*(n-134)+x


def table():
    rows = []
    for n, j, seq in examples():
        u, y, v = int(seq[0][28:-28]), seq[j], int(seq[-1][28:-28])
        rows.append(f"({u}, {y}, {v})")
    return """import DecimalReturn51

/-! Generated by scripts/decimal_sightings.py from results/decimal_51_widths.txt. -/
namespace DecimalReturn51
set_option maxHeartbeats 0
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024

def witnesses : List Row := [
  %s]

theorem all_widths (n : Nat) (h : 67 ≤ n) :
    ∃ x, Example n x := by
  by_cases bound : n < 152
  · have ok : consecutive 67 witnesses = true := by decide +kernel
    exact interval ok n h (by rw [show witnesses.length = 85 by decide]; omega)
  · have big := large (n-67) (by omega)
    rw [show 67+(n-67) = n by omega] at big
    exact ⟨_, big⟩

#print axioms all_widths
end DecimalReturn51
""" % ",\n  ".join(rows)


def prove(write):
    from scripts import proof_replay
    mods = (*proof_replay.replay.MODULES, "EndAgreement", "DecimalException",
            "DecimalLengths", "DecimalReturn51", "DecimalReturn51Table")
    names = ["DecimalReturn51."+k for k in ("large", "interval", "all_widths")]
    with TemporaryDirectory() as tmp:
        report = proof_replay.verify(Path(tmp), mods, names)
    readback = report.pop("statements")
    check("DecimalReturn51.Example" in "\n".join(readback), "exported example predicate")
    files = [ROOT/"formal"/(m+".lean") for m in mods]+[WIDTHS]
    report["inputs"] = {str(p.relative_to(ROOT)): proof_replay.replay.digest(p) for p in files}
    report["theorems"] = names
    store(PROOF, report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def verify(data, saved=None, folder=None, cuda=False):
    stats, cases = audit(data)
    cuts = trace(cases, folder) if folder else saved["trace"]
    outside = list(pairs(cases, cuts))
    overlap = overlaps(cases, outside)
    hits = middles(cases, folder, cuda) if folder else saved["hits"]
    counts = population(cases, outside, hits)
    size = sum(trials(j, n) for _, _, j in cases for n in range(13))
    return dict(through=THROUGH, data_sha256=sha256(data.encode()).hexdigest(),
                widths_sha256=sha256(WIDTHS.read_bytes()).hexdigest(), scans=stats,
                cases=[list(v) for v in cases], trace=cuts, short=overlap,
                trials=size, hits=hits, counts=counts)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true", help="full CUDA and CPU enumeration")
    ap.add_argument("--native", action="store_true", help="repeat the marked trace and CPU centers")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--width", type=int, help="only print a 51-step example of this width")
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    args = ap.parse_args()
    if args.width is not None:
        if args.width < 67 or args.write or args.native or args.search or args.lean:
            ap.error("use --width alone with at least 67 digits")
        print(width_example(args.width))
        return
    if args.write and not (args.search or args.lean):
        ap.error("--write requires --search or --lean")
    write = args.write and args.search
    data = scan(args.bin_dir, args.cache) if args.search else DATA.read_text()
    saved = None if write else json.loads(REPORT.read_text())
    result = verify(data, saved, args.bin_dir if args.search or args.native else None, args.search)
    code = table()
    if write:
        DATA.write_text(data)
        LEAN.write_text(code)
    else:
        check(DATA.read_text() == data and LEAN.read_text() == code, "search data or proof")
    store(REPORT, result, write)
    print("Shortest counts", result["counts"][0]["digits"], result["counts"][0]["sums"])
    if args.lean:
        prove(args.write)


if __name__ == "__main__":
    main()
