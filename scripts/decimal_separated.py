"""Preserve an entire finite reverse-and-add schedule at every large width.

The uniform decimal bound uses the seven-pair table. Its full verification
is intentionally separate. The long rows are replayed here to determine their
individual width requirements. The shorter rows only need their width cap.
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from decimal import Decimal, localcontext
import json
from math import comb, prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_seven_pairs as pairs  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_separated.json"
PROOF = ROOT/"results/decimal_separated_lean.json"
MODULES = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
           "MiddleDigits", "SeparatedCopies")
KEYS = ("all_widths", "twin_orbit", "twin_preserves", "surround_orbit",
        "surround_preserves", "redivide")
START, END, TIME = 19, 42, 47


def orbit(word, steps):
    check(word and word.isascii() and word.isdigit() and word[0] != "0", "nonstandard input")
    result = [word]
    with localcontext() as ctx:
        ctx.prec = len(word)+steps+1
        for _ in range(steps):
            a = result[-1]
            if len(a) < 640:
                result.append(str(int(a)+int(a[::-1])))
            else:
                result.append(format(Decimal(a)+Decimal(a[::-1]), "f"))
    return result


def lift(x, length, steps):
    """One witness at any admissible length. Verify every row as an integer."""
    ref = orbit(x, steps)
    d = length-len(x)
    check(d >= len(ref[-1]), "copies would overlap")
    y = x+"0"*(d-len(x))+x
    for v, u in zip(orbit(y, steps), ref, strict=True):
        check(v == u+"0"*(d-len(u))+u and (v == v[::-1]) == (u == u[::-1]),
              "twin mismatch")
    return y


def census():
    table = json.loads(pairs.REPORT.read_text())
    check(table["words"] == pairs.STOP-pairs.FIRST and
          table["quick"] == pairs.dd.db.digest(pairs.QUICK) and
          table["exceptions"] == pairs.dd.db.digest(pairs.TABLE), "different seven-pair table")
    short = table["short_witnesses"]
    # Native short codes have at most three additional pairs and one
    # center digit. One addition can increase the width by at most one.
    maximum = 2*21+45
    counts = Counter()
    peak, hardest = 0, []
    late = {}
    for v, t, m in pairs.rows():
        q = pairs.digits(v, 7)
        x, pal = pairs.dd.witness(q, m, t)
        size = len(x)+len(pal)
        counts[size] += 1
        if t >= 46:
            late[pairs.dd.encode(q)] = (t, size)
        if size > peak:
            peak, hardest = size, []
        if size == peak:
            hardest.append(pairs.dd.encode(q))
    check(sum(counts.values())+short == table["words"], "incomplete census")
    for t, words in ((46, table["step46"]), (47, pairs.SLOW)):
        check({q for q, (n, _) in late.items() if n == t} == set(words), "late words")
    at = {str(t): max(v for n, v in late.values() if n == t) for t in (46, 47)}
    return dict(words=table["words"], short_bound=maximum, short_words=short,
                exception_counts=pairs.nonzero(counts), largest=max(maximum, peak),
                largest_exceptions=hardest, late_bounds=at,
                source=pairs.dd.db.digest(pairs.REPORT))


def multiplicity(word):
    """Splits across TWO different copies of the word, including the middle."""
    check(int(word[0])+int(word[-1]) >= 10, "possible leading zero")
    return prod(min(a+1, 19-a) for a in (int(x)+int(y) for x, y in zip(word, word[::-1])))


def schedules():
    """All 120 shortest profiles. Every reciprocal pair can be chosen independently."""
    rows, per_word = [], {}
    seen = set()
    shortest = pairs.shortest()
    for item in shortest:
        w = item["word"]
        per_word[w] = 0
        for m in item["profiles"]:
            x = pairs.dd.example(pairs.dd.decode(w), m)
            run = orbit(x, TIME)
            check(len(x) == START and len(run[-1]) == END, "different block widths")
            check(run[1][0]+run[1][-1] == "15", "unexpected first image boundaries")
            check(run[-1] == item["palindrome"] and
                  all(u != u[::-1] for u in run[:-1]), "unexpected palindrome")
            q = tuple(int(a)+int(c) for a, c in zip(x, x[::-1]))
            check(q not in seen, "overlapping classes")
            seen.add(q)
            per_word[w] += multiplicity(x)
            rows.append(run)
    check(len({tuple(map(len, row)) for row in rows}) == 1, "block widths diverge")
    widths = list(map(len, rows[0]))
    distinct = [len(set(col)) for col in zip(*rows, strict=True)]
    step = distinct.index(1)
    return dict(profiles=len(seen), distinct=distinct[:step+1], merge_step=step,
                common_value=rows[0][step], common_palindrome=rows[0][-1],
                growth="".join(str(v-u) for u, v in zip(widths, widths[1:])),
                counts=per_word, pair_count=sum(per_word.values()),
                single_count=sum(a["count"] for a in shortest))


def placements(length, r, single):
    """Layouts with r matched pairs of blocks, with or without a central block."""
    check(r >= 0, "negative number of pairs")
    if r == 0:
        return int(single and length == START)
    spare = length-START-(2*r-1+int(single))*END
    if spare < 0 or (single and spare % 2):
        return 0
    return comb(spare//2+r-1, r-1)


def count(length, data, outer=None):
    """Count the construction, without asserting it exhausts the hitting integers."""
    c, k = data["pair_count"], data["single_count"]
    if outer is None:
        first = c
        answer = k if length == START else 0
    else:
        check(outer in data["counts"], "not a step-47 word")
        first = data["counts"][outer]
        answer = next(r["count"] for r in pairs.shortest()
                      if r["word"] == outer) if length == START else 0
    maximum = (length-START+END)//(2*END)
    for r in range(1, maximum+1):
        layouts = placements(length, r, False)+k*placements(length, r, True)
        answer += first*c**(r-1)*layouts
    return answer


def gap_count(length, data, outer=None):
    """All layouts in which each reflected pair of gaps uses sums 0 or 9.

    Resumming shorter inner layouts needs just one ring of the last
    END values of the same parity. Each shorter half-gap reduces the
    width by two. A gap of nines gains one factor 10 per such step.
    """
    check(length > 0, "positive length required")
    c, k = data["pair_count"], data["single_count"]
    if outer is not None:
        check(outer in data["counts"], "not a step-47 word")
        if length == START:
            return next(r["count"] for r in pairs.shortest() if r["word"] == outer)
    tail = deque(maxlen=END)
    zeros = nines = 0
    fill = 10**(END-START)
    weight = 1
    for width in range(length % 2, length+1, 2):
        if len(tail) == END:
            inner = tail[0]
            zeros += inner
            nines = 10*nines + fill*inner
        # Two outer blocks can also be the only ones. In that case
        # there is just one central gap, which can have odd length
        # only when its sum is zero.
        direct = int(width >= START+END)
        if width > 2*START and width % 2 == 0:
            weight *= 10
            direct += direct*weight
        total = k if width == START else c*(direct+zeros+nines)
        tail.append(total)
    return total if outer is None else total//c*data["counts"][outer]


def complementary(length, data):
    """Only gaps of uniform sum nine. Use the integer form of the recurrence."""
    check(length > 0, "positive length required")
    c, k = data["pair_count"], data["single_count"]
    if length == START:
        return k
    if length % 2:
        base, minimum = c*k*10**23, 103
    else:
        base, minimum = c*10**12, 62
    if length < minimum:
        return 0
    # Dividing by base*10^n gives a_n = a_(n-1)+(c/10^19)*a_(n-42).
    terms = deque(maxlen=END)
    for j in range((length-minimum)//2+1):
        if j < END:
            terms.append(base*10**j)
        else:
            terms.append(10*terms[-1]+c*10**23*terms[0])
    return terms[-1]


def layout(blocks, gaps, use_nines):
    """Choose a representative and compare it with the all-zero layout."""
    check(len(blocks) == len(gaps)+1 and len(gaps) == len(use_nines) and blocks,
          "one gap between each pair of neighbouring blocks")
    check(blocks == blocks[::-1] and gaps == gaps[::-1] and use_nines == use_nines[::-1],
          "layout must be reflected")
    check(all(len(x) == START for x in blocks) and all(g >= END-START for g in gaps),
          "invalid width or spacing")
    runs = [orbit(x, TIME) for x in blocks]
    check(len({tuple(map(len, row)) for row in runs}) == 1, "unequal schedules")
    check(all(len(seq[-1]) == END and seq[1][0]+seq[1][-1] == "15" and
              all(y != y[::-1] for y in seq[:-1]) and seq[-1] == seq[-1][::-1]
              for seq in runs), "incorrect hitting time or unavailable cancellation")
    words = [blocks[0]]
    for i, (g, active, x) in enumerate(zip(gaps, use_nines, blocks[1:], strict=True)):
        j = len(gaps)-1-i
        if not active or i > j:
            space = "0"*g
        elif i < j:
            space = "9"*g
        else:
            check(g % 2 == 0, "odd central gap cannot have sum nine")
            space = "0"*(g//2)+"9"*(g//2)
        words.extend([space, x])
    fresh = "".join(words)
    for t, y in enumerate(orbit(fresh, TIME)):
        current = [row[t] for row in runs]
        expected = current[0]+"".join("0"*(g+START-len(u))+u
                                      for g, u in zip(gaps, current[1:], strict=True))
        check(t < 2 or expected == y, "merger failed")
        check((y == y[::-1]) == (t == TIME), "wrong palindrome test")
    return fresh


def examples():
    starts = [entry["start"] for entry in pairs.shortest()]
    a, b = starts[0], starts[-1]
    return [layout([a, a], [24], [True]),
            layout([a, b, a], [23]*2, [True]*2),
            layout([a, b, b, a], [23, 24, 23], [False, True, False]),
            layout([a, b, a, b, a], [24, 26, 26, 24], [True, False, False, True])]


def report():
    data = schedules()
    lengths = (19, 61, 62, 103, 145, 1000)
    return dict(census=census(), blocks=data,
                zero_gaps={str(n): count(n, data) for n in lengths},
                zero_or_nine_gaps={str(n): gap_count(n, data) for n in lengths},
                all_nine_gaps={str(n): complementary(n, data) for n in lengths},
                examples=examples())


def proof(folder, write):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, ["Separated."+key for key in KEYS])
    data.update(inputs={"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                        for m in MODULES})
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    modes = p.add_mutually_exclusive_group()
    modes.add_argument("--lean", action="store_true", help="replay both proof checkers")
    modes.add_argument("--lookup", nargs=2, metavar=("WORD", "LENGTH"))
    modes.add_argument("--count", type=int, metavar="LENGTH", help="count layouts with zero or nine gap sums")
    p.add_argument("--write", action="store_true")
    opts = p.parse_args()
    if opts.write and (opts.lookup or opts.count is not None):
        p.error("a partial check cannot replace a report")
    if opts.lean:
        with TemporaryDirectory() as folder:
            proof(Path(folder), opts.write)
        return
    if opts.count is not None:
        check(opts.count > 0, "positive length required")
        print(Decimal(gap_count(opts.count, schedules())))
        return
    if opts.lookup:
        word, length = opts.lookup
        n = int(length)
        record = pairs.lookup(word)
        x = record["start"]
        t = record["witnessed_time"]
        if n == len(x):
            y = x
        else:
            if n < len(x)+len(record["palindrome"]):
                p.error("this witness needs length "+str(len(x))+" or at least "+
                        str(len(x)+len(record["palindrome"])))
            y = lift(x, n, t)
        print(json.dumps(dict(word=word, length=n, start=y, witnessed_time=t,
                              minimum_proved=record["minimum_proved"]), indent=2))
        return
    data = report()
    store(REPORT, data, opts.write)
    print("All seven-pair words from width", data["census"]["largest"])
    print("Choices per pair of shortest blocks:", data["blocks"]["pair_count"])


if __name__ == "__main__":
    main()
