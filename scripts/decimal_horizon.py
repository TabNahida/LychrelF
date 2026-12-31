"""Two deeper passes over the periodic growth census through period 53."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_periods as p  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_horizon.json"
WORDS = ROOT/"results/decimal_horizon.txt"
CAPS = (30_000_000, 60_000_000)


def parse(text):
    out = {}
    for row in text.splitlines():
        word, *entries = row.split()
        d, m, a, b = map(int, entries)
        check(p.canonical(word) and word not in out, "primitive rotation")
        check(4 <= d <= 64 and 0 <= m < 1 << len(word) and min(a, b) >= 0, "fields")
        out[word] = (d, m, a, b)
    check(text == p.encode(out), "word order")
    return out


def original():
    text = p.WORDS.read_text()
    data = json.loads(p.REPORT.read_text())
    p.verify_files(data, json.loads(p.PLAN.read_text()), text)
    return parse(text), data["bound"]


def nested(kept, previous):
    for word, (d, bits, _, _) in kept.items():
        check(word in previous and d >= previous[word][0], "lost depth")
        check(bits & ~previous[word][1] == 0, "reintroduced phase")
        check(all(w == "0" or not bits >> i & 1 for i, w in enumerate(word)),
              "growth at a possible visit")


def profile(kept, previous, initial, reports):
    nested(kept, previous)
    n = len(previous)
    for cap, data in zip(CAPS, reports, strict=True):
        check(data["cap"] == cap and data["tested"] == n and
              0 < data["surviving"] <= n, "stage order")
        n = data["surviving"]
    c = p.profile(kept)
    check((n, reports[-1]["unmarked"]) == (c["words"], c["unmarked"]), "totals")
    absent = [i for i, _, a, _ in c["by_period"] if not a]
    clear = [i for i, _, a, b in c["by_period"] if a and a == b]
    special = json.loads(p.exclusion.REPORT.read_text())
    block = special["word"]
    first = min(block[j:]+block[:j] for j in range(len(block)))
    check(len(block) == 53 and special["radius"] == 472 and
          special["number_of_additions"] == 945, "separate window")
    extra = kept[first][1].bit_count()
    check(extra == 7, "phase count on the 53-step example")
    p32, = [w for w in previous if len(w) == 32]
    check(p32 not in kept, "period 32")
    visits = dict(separate_block=first, additional_phases_removed=extra,
                  possible_blocks=c["words"]-c["unmarked"]-1, possible_phases=c["phases"]-extra)
    return dict(initial_bound=initial, initial_sha256=p.digest(p.encode(previous)),
                bound=max([initial]+[data["rejection_bound"] for data in reports]),
                stages=reports, absent_periods=absent, all_unmarked_periods=clear, census=c,
                with_separate_window=visits)


def collect(reader):
    previous, initial = original()
    reports = []
    kept = previous
    for cap in CAPS:
        seq = sorted(kept)
        request = "".join(w+"\n" for w in seq)
        outputs = [reader(tool, cap, request) for tool in p.ENGINES]
        layer, data = p.stage(seq, outputs, cap)
        nested(layer, kept)
        reports.append(data)
        kept = layer
    return profile(kept, previous, initial, reports), p.encode(kept)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="run both engines at both budgets")
    parser.add_argument("--threads", type=int, default=2, help="simultaneous cycles per engine")
    parser.add_argument("--write", action="store_true", help="replace the summary and word file")
    args = parser.parse_args()
    check(1 <= args.threads <= 64 and (not args.write or args.search), "check options")

    def run(tool, cap, request):
        print("Checking", tool, "at", cap, flush=True)
        return p.native(tool, "check", cap, args.threads, stdin=request)

    if args.search:
        data, words = collect(run)
    else:
        words = WORDS.read_text()
        data = profile(parse(words), *original(), json.loads(REPORT.read_text())["stages"])
    store(REPORT, data, args.write)
    if args.write:
        WORDS.write_text(words)
    check(words == WORDS.read_text(), "census changed")
    c = data["census"]
    print(c["words"], "blocks,", c["phases"], "possible phases,", c["unmarked"],
          "zero masks at", data["bound"], "steps.")


if __name__ == "__main__":
    main()
