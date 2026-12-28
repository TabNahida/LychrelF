"""Fixed-depth decimal returns every twelve additions.

Generate all admissible exterior cuts. Check the first two rounds' prefix
filters independently of the column solver and replay every saved profile
using ordinary Python integers. The native CPU and CUDA solvers have the
same input and output formats.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from math import prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_batch as batch, decimal_exterior as e  # noqa: E402
from scripts import decimal_lifetime as dl, decimal_tracking as t  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_fixed.json"
PROFILES = ROOT/"results/decimal_fixed.txt"
# (first gap, last gap, save from this many rounds, prefix pairs)
PLAN = ((0, 4, 2, 0), (5, 7, 3, 0), (8, 9, 4, 3), (10, 11, 5, 4),
        (12, 13, 6, 4), (14, 14, 7, 4), (15, 15, 7, 5),
        (16, 16, 8, 5), (17, 18, 8, 5), (19, 19, 9, 5))
LIMIT = 12


def pack(bits, cut):
    return bytes(e.pack("H" if bit == "1" else "O", a, c)
                 for bit, (a, c) in zip(bits, cut, strict=True))


def outside(ex):
    """The same exterior sums can be realized by different cut words.
    The first new pair sum after a cut can also be a short center.
    """
    groups = defaultdict(list)
    rows = {}
    for j, (d, i, path, q) in enumerate(ex.data):
        if d > 73:
            continue
        groups[d, i, q].append(j)
        row = pack(dl.rotate(t.BITS, i), dl.rotate(path[-1], i))
        if e.possible(row):
            rows[j] = row
    entries, doubles = [], []
    for index, (_, options) in enumerate(sorted(groups.items())):
        for j in options:
            if j not in rows:
                continue
            entries.append((j, index, rows[j]))
            for k in options:
                if k not in rows:
                    continue
                both = rows[j]+rows[k]
                if e.possible(both):
                    doubles.append((j, both))
                if k >= j:
                    continue
                first = next((a for a, (u, v) in enumerate(zip(rows[j], rows[k])) if u != v), None)
                check(first is not None, "duplicate cut")
                mode, a, c = e.letter(rows[j][first])
                other, b, h = e.letter(rows[k][first])
                check((mode, c) == (other, h) and abs(a-b) == (1 if mode == "O" else 10),
                      "two realizable choices from one integer")
    profile = dict(paths=sum(map(len, groups.values())), groups=len(groups),
                   rows=len(entries), pairs=len(doubles))
    return entries, doubles, profile


def inputs(entries, doubles):
    return ("".join(f"{j} {i} "+" ".join(map(str, row))+"\n" for j, i, row in entries),
            "".join(f"{i} "+"".join(chr(97+x) for x in row)+"\n" for i, row in doubles))


@cache
def predecessor(u, mask):
    return e.pre(u, mask) & e.SUMS


def prefixes(row, parents, k, reverse):
    """Solve for the high block as a single integer. A further freely
    evolving pair is necessary because at least two digits remain.
    """
    n = 10**k
    steps = []
    for u in row:
        mode, a, c = e.letter(u)
        steps.append((10 if mode == "H" else 1, n*a, c))

    @cache
    def allowed(j, high, low):
        if j == len(steps):
            return e.SUMS
        scale, delta, bit = steps[j]
        carry, x = divmod(low+bit, n)
        h = high+delta
        mask = 0
        for y in range(max(0, h//scale), min(n, (h+1)//scale+1)):
            key = e.pack("O" if scale == 1 else "H", h-scale*y, carry)
            tail = allowed(j+1, y+reverse[x], x+reverse[y])
            if tail:
                mask |= predecessor(key, tail)
        return mask

    result = []
    for parent in parents:
        h, l, val = 0, 0, parent
        for i in range(k-1):
            val, q = divmod(val, 19)
            h += 10**i*q
            l = 10*l+q
        for q in range(19):
            if allowed(0, 10*h+q, (n//10)*q+l):
                result.append(parent*19+q)
    allowed.cache_clear()
    return result


def filters(pairs, max_depth):
    previous = [[0] for _ in pairs]
    for depth in range(1, max_depth+1):
        reverse = [int(str(j).zfill(depth)[::-1]) for j in range(10**depth)]
        combined = defaultdict(set)
        for j, (tag, row) in enumerate(pairs):
            if previous[j]:
                previous[j] = prefixes(row, previous[j], depth, reverse)
                combined[tag].update(previous[j])
        blob = "".join(f"{tag} {len(v)} "+" ".join(map(str, sorted(v)))+"\n"
                       for tag, v in sorted(combined.items()) if v)
        yield depth, sum(map(len, combined.values())), blob


def decode(code, m):
    check(m >= 0 and code >= 0, "negative input")
    pairs = []
    for _ in range(m//2):
        code, q = divmod(code, 19)
        pairs.append(q)
    check(code < (10 if m%2 else 1), "code outside middle")
    return tuple(pairs), str(code) if m%2 else ""


def exterior_sums(x, depth):
    return tuple(int(a)+int(b) for a, b in zip(x[:depth], x[::-1]))


def signature(x, d):
    """Recover the cut from the two observed ends, without a middle model."""
    bits, offsets = "", []
    for _ in range(12):
        y = str(int(x)+int(x[::-1]))
        growth = len(y)-len(x)
        a = int(x[:d])+int(x[-d:][::-1])-10**growth*int(y[:d])
        c, rem = divmod(int(x[-d:])+int(x[:d][::-1])-int(y[-d:]), 10**d)
        check(not rem and 0 <= c <= 1 and -1 <= a < 10**growth, "exterior cut")
        bits += str(growth)
        offsets.append((a, c))
        x = y
    return pack(bits, offsets)


def one(ex, entries):
    """Include the first-round minima, even with no middle digits."""
    hits = []
    for tag, _, row in entries:
        d = ex.data[tag][0]
        for m in (0, 1):
            for code in range(10**m):
                x = ex.seed(tag, d, str(code) if m else "")
                y = t.halves.images(x, 12)[-1]
                if x[:d] == y[:d] and x[-d:] == y[-d:] and signature(x, d) == row:
                    hits.append((m, tag, code, 1))
    return hits


def replay(ex, hit, offset=0):
    """Check a representative, including the first failed sum comparison.
    The only possible literal exterior is copied from the first image.
    """
    m, tag, code, rounds = hit
    d, phase, path, last = ex.data[tag]
    d += offset
    q, z = decode(code, m)
    seed = ex.seed(tag, d, dl.sample(q, z))
    target = exterior_sums(seed, d)
    check(len(seed) == 2*d+m and target[-7:] == last and any(v%2 for v in target),
          "initial sum pattern")
    check(signature(seed, d) == pack(dl.rotate(t.BITS, phase), dl.rotate(path[-1], phase)),
          "wrong first cut")
    literal = rounds
    x = seed
    for r in range(1, rounds+1):
        for _ in range(12):
            check(x != x[::-1], "palindrome during return")
            x = str(int(x)+int(x[::-1]))
        check(len(x) == len(seed)+3*r and exterior_sums(x, d) == target, "missing sum return")
        if (x[:d], x[-d:]) != (seed[:d], seed[-d:]):
            literal = min(literal, r-1)
    check(literal and x != x[::-1], "first or final exterior")
    if 1 < rounds < LIMIT:
        for _ in range(12):
            x = str(int(x)+int(x[::-1]))
        check(exterior_sums(x, d) != target, "underreported duration")
    return seed, literal, prod(min(v+1, 19-v) for v in q)


def collect(file, entry_ids, lo, hi, threshold, depth, count):
    """Check the census against every saved profile at its reporting threshold."""
    current, seen, buckets = lo, set(), Counter()
    hits, totals = [], {}
    with file.open() as stream:
        for line in stream:
            check(line.endswith("\n"), "truncated search record")
            op, *fields = line.split()
            values = list(map(int, fields))
            check(values[0] == current <= hi, "width order")
            if op == "F":
                m, tag, code, rounds = values
                check(threshold <= rounds <= LIMIT and tag in entry_ids, "invalid profile")
                decode(code, m)
                check((tag, code) not in seen, "duplicate profile")
                seen.add((tag, code))
                buckets[rounds] += 1
                hits.append((m, tag, code, rounds))
                continue
            check(op == "D" and len(values) == LIMIT+1, "totals")
            m, trials, *row = values
            check((not depth or m >= 2*depth+2) and
                  trials == count*19**(m//2-depth)*(10 if m%2 else 1), "trial count")
            check(trials >= row[0] and row == sorted(row, reverse=True) and row[-1] >= 0,
                  "non-monotone survival counts")
            for r in range(threshold, LIMIT+1):
                check(sum(buckets[j] for j in range(r, LIMIT+1)) == row[r-2], "missing profiles")
            totals[m] = row
            current += 1
            seen.clear()
            buckets.clear()
    check(current == hi+1, "missing census")
    return hits, totals


def search(folder, entries, doubles, read, cuda, python_filter):
    folder.mkdir(exist_ok=True, parents=True)
    source, both = folder/"entries.txt", folder/"pairs.txt"
    for file, s in zip((source, both), inputs(entries, doubles), strict=True):
        if not read:
            file.write_text(s)
        check(file.read_text() == s, "changed exterior input")
    depths = sorted({k for _, _, _, k in PLAN if k})
    sizes = {0:len(entries)}
    digests = {}
    for k in depths:
        out = folder/f"filter{k}.txt"
        if not read:
            dl.db.run("decimal_filter", k, source=both, output=out)
        sizes[k] = sum(int(line.split()[1]) for line in out.read_text().splitlines())
        digests[str(k)] = dl.db.digest(out)
    if python_filter:
        for k, count, text in filters(doubles, max(depths)):
            if k in depths:
                check(sizes[k] == count and (folder/f"filter{k}.txt").read_text() == text,
                      "independent prefix check")
                print("prefix depth", k, "verified", count, flush=True)
    engine = "cuda_fixed" if cuda else "decimal_fixed"
    live = {tag for tag, _, _ in entries}
    hits, all_counts = [], {}
    for lo, hi, threshold, depth in PLAN:
        out = folder/f"search{lo}.txt"
        if not read:
            dl.db.run(engine, lo, hi, threshold, depth, folder/f"filter{depth}.txt",
                      source=source, output=out)
        cases, totals = collect(out, live, lo, hi, threshold, depth, sizes[depth])
        hits.extend(cases)
        all_counts.update(totals)
        print("gap", lo, hi, "profiles", len(cases), flush=True)
    return hits, all_counts, {str(k): v for k, v in sizes.items()}, digests


def least(x, d, literal):
    """Minimize the left digit of each free split; the right is then forced."""
    if literal:
        return x[:d]+x[d:-d][::-1]+x[-d:]
    q = dl.sums(x)
    a = [max(int(j == 0), v-9) for j, v in enumerate(q)]
    b = [v-t for t, v in zip(a, q, strict=True)]
    z = x[len(q):len(x)-len(q)]
    return "".join(map(str, a))+z+"".join(map(str, reversed(b)))


def shortest(table, rows, r):
    """Every longer comparison restricts to 71 pairs at the same total width."""
    data = []
    for row in rows:
        if row["depth"] != 71:
            continue
        m = row["gap"]
        literal = row["test"] == "digits"
        options = [(w, x) for _, _, same, w, x in table[m, 71, r] if not literal or same]
        words = [least(x, 71, literal) for w, x in options]
        check(len(set(words)) == len(words) == row["profiles"], "ambiguous minimum")
        total = 0
        for w, x in options:
            if not literal:
                q = exterior_sums(x, 71)
                w *= min(q[0], 19-q[0])*prod(min(t+1, 19-t) for t in q[1:])
            total += w
        x = min(words)
        check(x[0] != "0" and len(x) == 142+m and total > 0, "shortest input")
        orbit = t.halves.images(x, 12*r)
        check(all(y != y[::-1] for y in orbit), "shortest has a palindrome")
        for y in orbit[::12]:
            check(exterior_sums(x, 71) == exterior_sums(y, 71), "shortest sum mismatch")
            if literal:
                check(x[:71] == y[:71] and x[-71:] == y[-71:], "shortest digit mismatch")
        data.append(dict(test=row["test"], width=142+m, profiles=len(words), starts=total, least=x))
    check([v["test"] for v in data] == ["sums", "digits"], "missing minimum at depth 71")
    return data


def summarize(ex, first, hits, counts):
    """Minimize the gap for each depth residue, and also over all depths."""
    table = defaultdict(list)
    distinct = set()
    thresholds = {m:r for lo, hi, r, _ in PLAN for m in range(lo, hi+1)}
    maximum = max(thresholds)
    check(sorted(counts) == list(range(maximum+1)), "missing gap")
    for claim in sorted(first+hits):
        m, tag, code, rounds = claim
        threshold = 1 if rounds == 1 else thresholds[m]
        d, i, path, q = ex.data[tag]
        key = (d, i, q, m, code, threshold)
        check(key not in distinct, "overlapping exterior choices")
        distinct.add(key)
        x, literal, weight = replay(ex, claim)
        for r in range(threshold, rounds+1):
            table[m, d, r].append((tag, code, literal >= r, weight, x))
    result = []
    for r in range(1, LIMIT+1):
        rows = []
        for d in range(71, 74):
            for test in ("sums", "digits"):
                for m in range(maximum+1):
                    options = [v for v in table.get((m, d, r), ()) if test == "sums" or v[2]]
                    if options:
                        break
                    # A high reporting threshold suppresses shorter runs.
                    # They are never used to prove a missing minimum.
                    check(r >= thresholds[m] or r == 1 and m <= 1, "missing low-round candidates")
                else:
                    continue
                data = dict(depth=d, test=test, gap=m, profiles=len(options))
                if test == "digits":
                    data["starts"] = sum(w for _, _, _, w, _ in options)
                rows.append(data)
        if not rows:
            break
        low = min(v["gap"] for v in rows)
        check(any(v["test"] == "digits" and v["gap"] == low for v in rows),
              "global minima differ")
        candidates = []
        for d in range(71, 74):
            for tag, code, literal, _, _ in sorted(table.get((low, d, r), ())):
                if literal:
                    candidates.append([d, tag, code])
        result.append(dict(rounds=r, gap=low, by_depth=rows, shortest=shortest(table, rows, r),
                           literal_minimizers=candidates))
    return result


def verify(folder, read=False, cuda=False, python_filter=True):
    ex = t.Exterior()
    entries, doubles, profile = outside(ex)
    hits, counts, sizes, digests = search(folder, entries, doubles, read, cuda, python_filter)
    first = one(ex, entries)
    check(len(first) == 39, "one-round templates")
    minima = summarize(ex, first, hits, counts)
    compressed = "".join(" ".join(map(str, row))+"\n" for row in sorted(first+hits))
    return (dict(exterior=profile, plan=[list(r) for r in PLAN],
                 prefixes=sizes, filters=digests, profiles=len(first)+len(hits),
                 sha256=sha256(compressed.encode()).hexdigest(),
                 survival=[counts[i] for i in range(len(counts))], minima=minima), compressed)


def winners(ex, data):
    """Group literal starts by their shared ends for simultaneous Lean checks."""
    groups = defaultdict(list)
    for row in data["minima"]:
        m, r = row["gap"], row["rounds"]
        for depth, tag, code in row["literal_minimizers"]:
            q, z = decode(code, m)
            check(ex.data[tag][0] == depth, "wrong class")
            seed = ex.seed(tag, depth, dl.sample(q, z))
            for delta in (0, 3, 6):
                d = depth+delta
                check(seed == ex.seed(tag, d, dl.sample(q, z)), "exterior rotation")
                i = t.halves.phase(seed)
                h, a, b, l = t.halves.frames()[i]
                check(seed[:61] == h+a*3 and seed[-61:] == b*3+l, "regular frame")
                groups[r, d, i, seed[:d], seed[-d:]].append(seed)
                seed = t.halves.pad(seed)
    return groups


def programs(ex, data):
    lines = batch.header("DecimalTrackFrames")
    keys, used = [], set()
    for j, ((r, d, i, _, _), seeds) in enumerate(sorted(winners(ex, data).items())):
        row = f"row{i}"
        edge = f"repeat{r}_{i}"
        if edge not in used:
            used.add(edge)
            lines.extend([f"def {edge} : List (Action 10) := (List.replicate {r} path{i}).flatten",
                          f"theorem edge{edge} : exterior {row} 12 {row} 0 {edge} = true := by",
                          "  decide +kernel", ""])
        name = f"fixed{r}_{d}_{j}"
        columns = batch.columns(seeds, d, 61, 12*r)
        batch.group(lines, keys, name, row, "edge"+edge, columns, 12, r, d, regular=True)
    lines.extend(["end DecimalBatch", ""])
    return {"DecimalFixed": "\n".join(lines)}, keys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--read", type=Path, help="replay retained search outputs")
    group.add_argument("--keep", type=Path, help="retain the input, filters and search outputs")
    parser.add_argument("--cuda", action="store_true", help="use CUDA for the final exhaustive search")
    parser.add_argument("--skip-filter-check", action="store_true", help="skip Python prefix reconstruction")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        data, text = verify(args.read or args.keep or Path(tmp), bool(args.read),
                            args.cuda, not args.skip_filter_check)
    store(REPORT, data, args.write)
    if args.write:
        PROFILES.write_text(text)
    check(PROFILES.read_text() == text, "changed profiles")
    if args.lean:
        batch.replay("decimal_fixed", "DecimalTrackFrames", *programs(t.Exterior(), data), args.write)


if __name__ == "__main__":
    main()
