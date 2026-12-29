"""Census of 53-step returns after removing the middle or leaving one or two digits.

Run with --rebuild to generate all rows using C++ and with --cuda for a
full integer search on the GPU. The default checks the saved positive rows
using decimal_orbit and tests the second return of each one.
"""
from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_53_long as large, decimal_53_rounds as rounds  # noqa: E402
from scripts import decimal_insertion as central, end_witness as literal  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

db = rounds.db
SOURCE = ROOT/"results/decimal_splices.txt"
REPORT = ROOT/"results/decimal_splices.json"
DEPTH, PERIOD = large.WIDTH, len(large.BITS)
CHOICES = (1, 10, 19)


def endpoints(reference=large):
    """Use Python integers to rebuild the 53 reference words."""
    seed = x = reference.DIGITS.read_text().strip()
    words = []
    depth = reference.WIDTH
    check(len(reference.BITS) == PERIOD, "reference spacing")
    for e in map(int, reference.BITS):
        words.append(x)
        n = literal.parse(x, 10)+literal.parse(x[::-1], 10)
        x = literal.render(n, len(x)+e, 10)
        check(x[0] != "0", "growth")
    check(seed[:depth]+seed[-depth:] == x[:depth]+x[-depth:], "reference ends")
    # Three digits at each end determine the phase in this particular sample.
    check(len({w[:3]+w[-3:] for w in words}) == PERIOD, "phase discrimination")
    return words


def centres(m, q):
    if m == 0:
        return [""]
    if m == 1:
        return [str(q)]
    return [str(i)+str(q-i) for i in range(10) if 0 <= q-i <= 9]


def read(text, depth=DEPTH):
    """Parse in generator order. Counts are per phase, depth and centre class."""
    rows = iter(text.splitlines())
    for m, count in enumerate(CHOICES):
        group = []
        previous = None
        for line in rows:
            tag, *numbers = line.split()
            if tag == "D":
                check(list(map(int, numbers)) ==
                      [m, depth*PERIOD*count, len(group), sum(r[4] for r in group)],
                      "incorrect totals")
                break
            check(tag == "F" and len(numbers) == 6, "format")
            d, t, length, q, literal_match = map(int, numbers[:-1])
            key = d, t, q
            centre = "" if numbers[-1] == "-" else numbers[-1]
            check(1 <= d <= depth and 0 <= t < PERIOD and length == m and
                  0 <= q < count and literal_match in (0, 1) and
                  m <= len(centre) <= m+PERIOD and all("0" <= c <= "9" for c in centre) and
                  (previous is None or previous < key), "row")
            previous = key
            group.append((d, t, m, q, literal_match, centre))
        else:
            raise ValueError("missing subtotal")
        yield from group
    check(next(rows, None) is None, "trailing data")


def identity(frame, t, d, middle):
    """Canonical key, also when a two-digit centre is counted at the next empty cut."""
    length = 2*d+len(middle)
    if length < 7:
        return frame[:d]+middle+frame[-d:]
    core = middle or frame[d-1]+frame[-d]
    return length, t, core


def run(word, times):
    r = subprocess.run([db.ENGINE/"decimal_orbit", "-", str(times), "--matches", str(PERIOD)],
                       input=word+"\n", check=True, text=True, capture_output=True)
    table, body = r.stdout.split("growth ")
    rows = rounds.read_matches(table.splitlines(), times//PERIOD, len(word))
    growth, _, _, _, end = body.splitlines()
    check(len(growth) == times and end.startswith("last "), "orbit")
    return rows, growth, end[5:]


def audit(frame, row):
    d, t, m, q, exact, centre = row
    # The class representative may differ from the one used by the CPU.
    # The first sum already forgets how the two central digits were split.
    middle = centres(m, q)
    word = frame[:d]+middle[-1]+frame[-d:]
    [(a, b, sums)], bits, final = run(word, PERIOD)
    check(sums >= d and exact == int(min(a, b) >= d) and final[d:-d] == centre, "first return")
    if exact:
        check(final[:d]+final[-d:] == word[:d]+word[-d:], "literal ends")
    else:
        check(all(ord(word[j])+ord(word[-1-j]) == ord(final[j])+ord(final[-1-j])
                  for j in range(d)), "opposite sums")
    if d >= 3:
        check(bits == large.BITS[t:]+large.BITS[:t], "growth rotation")
    [(a1, b1, sums1), (a2, b2, sums2)], _, _ = run(word, 2*PERIOD)
    check((a, b, sums) == (a1, b1, sums1), "prefix replay")
    return [identity(frame, t, d, z) for z in middle], min(a2, b2)-d, sums2-d


def summary(text, frames):
    all_sums, all_digits = set(), set()
    by_size = []
    rows = list(read(text))
    for size, count in enumerate(CHOICES):
        sums, digits = set(), set()
        ordinary = wide = returns = exact = 0
        at_depth = Counter()
        double_digits = double_sums = 0
        residual = []
        for row in rows:
            d, t, m, q, same, centre = row
            if size != m:
                continue
            words, delta, change = audit(frames[t], row)
            sums.update(words)
            returns += 1
            double_sums += int(change >= 0)
            if d >= 3:
                residual.append(change)
            if not same:
                continue
            double_digits += int(delta >= 0)
            digits.update(words)
            exact += 1
            at_depth[d] += 1
            if d >= 3:
                ordinary += 1
            if d >= 21145:
                wide += 1
        all_sums.update(sums)
        all_digits.update(digits)
        by_size.append(dict(middle=size, tested=DEPTH*PERIOD*count, returned=returns,
                            literal=exact, inputs_with_sums=len(sums), inputs_with_digits=len(digits),
                            literal_depths=len(at_depth), max_literal_depth=max(at_depth),
                            literal_at_least_3=ordinary, literal_at_least_21145=wide,
                            same_sums_twice=double_sums, same_digits_twice=double_digits,
                            min_second_sum_loss_above_two=-max(residual)))
    w = central.WITNESS
    check((w.width, 6, 0, 0, 1, w.insertion) in rows and
          w.digits.read_text().strip() == frames[6][:w.width]+frames[6][-w.width:],
          "central insertion")
    return dict(depth=DEPTH, period=PERIOD, source=db.digest(large.DIGITS),
                rows_sha256=rounds.filehash(text), counts=by_size,
                distinct_inputs_with_sums=len(all_sums), distinct_inputs_with_digits=len(all_digits))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rebuild", action="store_true")
    p.add_argument("--cuda", action="store_true")
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    if args.write and not args.rebuild:
        p.error("--write needs --rebuild")
    text = (db.run("decimal_splices", DEPTH, 0, 2, source=large.DIGITS) if args.rebuild
            else SOURCE.read_text())
    if args.cuda:
        check(text == db.run("cuda_splices", DEPTH, 0, 2, source=large.DIGITS), "GPU census")
    data = summary(text, endpoints())
    if args.write:
        SOURCE.write_text(text)
    else:
        check(text == SOURCE.read_text(), "census")
    store(REPORT, data, args.write)
    print("Checked", sum(v["returned"] for v in data["counts"]), "returned classes.")


if __name__ == "__main__":
    main()
