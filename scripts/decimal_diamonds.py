"""Check decimal samples no more than twelve steps apart.

Use direct addition on the two halves and exact small integer witnesses.
The optional proof pass includes the transfer to arbitrary positive integers.
"""
from __future__ import annotations

import argparse
from functools import cache
from itertools import product
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_templates as t  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_diamonds.json"
PROOF = ROOT/"results/decimal_diamonds_lean.json"
MODULES = tuple("""
CodedLychrel EndpointGrowth DyadicGrowth Ordinary MiddleDigits
MiddleFlat MiddleGrowth MiddleDefect MiddleBound MaximumWord
MaximumFactor MaximumTime MaximumSplit MaximumCross GuardColumns
GuardStep GuardReference GuardTime GuardFirst GuardCopy
CopyColumns GaugeColumns TemplateScore HexLiteral TemplateTable
TemplateStep TemplateCheck TemplateRun TemplateCases TemplateSampling
SpacingCheck SpacingGap SpacingSurvey SpacingColumns SpacingBlocked
SpacingBound Spacing SpacingExamples

""".split())
KEYS = ["DecimalRead.Template.Spacing."+s for s in (
    "only", "atMostOne", "contact", "phase", "growth", "afterTen", "fromStart", "withinTen",
    "upgrade", "seven", "fourth", "eight", "nine", "tenth", "thirteen")]
SAMPLES = [(100119553, 7, 4), (17832199996, 11, 8), (79049399899, 12, 9),
           (100041996497, 13, 10)]
DIAMONDS = set(range(8)) | set(range(36, 54))


@cache
def moves(q):
    """Ordinary decimal integers in the two orders, allowing either carry."""
    seq = [t.ALPHABET.index(c) for c in q]
    a = "".join(str(min(v, 9)) for v in seq)
    b = "".join(str(max(0, v-9)) for v in seq)
    high = int(a)+int(b)
    n = len(q)
    low = str(int(a[::-1])+int(b[::-1])).zfill(n)[::-1][:n]
    values = set()
    for bit in (0, 1):
        word = str(high+bit)
        front = word[:n]
        out = "".join(t.ALPHABET[int(x)+int(y)] for x, y in zip(front, low))
        values.add((out, len(word)-n, front == low))
    return sorted(values)


def labels():
    names, nxt, bits = t.palette()
    entries = {}
    for i in sorted(DIAMONDS):
        s = names[i]
        for tail in t.ALPHABET if len(s) == 3 else ("",):
            check(s+tail not in entries, "overlap")
            entries[s+tail] = i
    return entries, nxt, bits


def returns(bound):
    """Stop as soon as a diamond appears. Keep the *time* of every alignment."""
    table, nxt, bits = labels()

    def visit(path, phase, predictions, aligned):
        k = len(path)
        for q, bit, match in moves(path[-1]):
            p = path+[q]
            g = predictions and bit == bits[phase]
            a = aligned+[k] if match else aligned
            if q in table:
                yield p, g and table[q] == nxt[phase], a
            elif k < bound:
                yield from visit(p, nxt[phase], g, a)

    for q, i in table.items():
        yield from visit([q], i, True, [])


def extend(path, extra):
    """All deeper starting words with some lift of this four-column path."""
    for digits in product(t.ALPHABET, repeat=extra):
        first = path[0]+"".join(digits)
        group = {first}
        for p in path[1:]:
            group = {y for q in group for y, _, _ in moves(q) if y.startswith(p)}
            if not group:
                break
        if group:
            yield first


def profile(x, n):
    table, nxt, bits = labels()
    start, seen, hits, gains, predicted = x, [], [], "", ""
    for j in range(n+1):
        s = str(x)
        q = "".join(t.ALPHABET[int(a)+int(b)] for a, b in zip(s[:4], s[::-1]))
        if q in table:
            seen.append([j, table[q]])
        if j == 0:
            phase = table[q]
        elif s == s[::-1]:
            hits.append([j, s])
        if j < n:
            x += int(s[::-1])
            gains += str(len(str(x))-len(s))
            predicted += str(bits[phase])
            phase = nxt[phase]
    return dict(start=str(start), steps=n, observed=seen, hits=hits, growth=gains,
                forecast=predicted, expected=phase, end=str(x))


def calculate():
    table = labels()[0]
    cases = list(returns(12))
    check(all(ok for _, ok, _ in cases), "incorrect prediction")
    marked = [(p, a) for p, _, a in cases if a]
    check(marked == [("455A 8AB0 H131 8944 GI88 7GHG FDGE 6ABC".split(), [4]),
                     ("7GHC FDG6 6ABD D148 455C 8AB4 H13A 8944 GI88 7GHG FDGE 6ABC".split(), [8])],
          "unexpected alignments")
    for p, _, _ in cases:
        for end, before in (("455A", "D146"), ("7GHC", "GI8D"), ("GI8D", "8946")):
            check(p[-1] != end or p == [before, end], "extra predecessor")
        check(p[-1] != "8946" or p[-2] in ("H133", "H13C"), "unexpected incoming step")
    short = ["D146"]+marked[0][0][:5]
    a = ["H13C", "8946", "GI8D"]+marked[1][0][:4]
    b = ["H133"]+a[1:]
    check(not list(extend(short, 1)) and not list(extend(a, 1)), "five-column obstruction")
    check(list(extend(b, 1)) == ["H1339"] and list(extend(b, 2)) == ["H13399"],
          "intermediate columns")
    check(not list(extend(b, 3)), "seven-column obstruction")
    examples = []
    for x, n, hit in SAMPLES:
        z = profile(x, n)
        check(z["growth"] == z["forecast"] and z["expected"] == z["observed"][-1][1], "phase")
        check(z["observed"][-1][0] == n and [j for j, _ in z["hits"]] == [hit], "example")
        check(all(b[0]-a[0] <= 12 for a, b in zip(z["observed"], z["observed"][1:])), "gap")
        examples.append(z)
    error = profile(140479597, 13)
    check(error["observed"] == [[0, 2], [13, 6]] and error["expected"] == 7 and
          error["growth"] != error["forecast"], "thirteen-step control")
    return dict(labels=len(DIAMONDS), starts=len(table), returns=len(cases),
                aligned=[dict(path=p, at=m) for p, m in marked], examples=examples, error=error)


def kernel(folder, write):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, KEYS)
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="compile and replay both kernels")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    check(t.SOURCE.read_text() == t.source(), "label table differs from Lean")
    result = calculate()
    store(REPORT, result, args.write)
    print(result["starts"], "starts,", result["returns"], "first returns.", flush=True)
    if args.lean:
        with TemporaryDirectory() as folder:
            kernel(Path(folder), args.write)


if __name__ == "__main__":
    main()
