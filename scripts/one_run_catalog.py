#!/usr/bin/env python3
"""Generate one directly certified ordinary family per base in the new searches."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.period_three_word import shortest_path

RESULTS = ROOT / "results"


@dataclass(frozen=True)
class Family:
    base: int
    schedule: str
    digit: int
    seed: tuple

    @property
    def width(self):
        return len(self.seed)//2

    def word(self, k=0):
        if type(k) is not int or k < 0:
            raise ValueError("k must be a nonnegative integer")
        w = self.width
        return self.seed[:w]+(self.digit,)*k+self.seed[w:]

    def shortened(self):
        """Absorb the last pair at phase one of a single-overflow return."""
        if self.schedule.count("1") != 1 or not self.schedule.endswith("1"):
            raise ValueError("requires a single overflow as the last step")
        phase = step(self.base, self.seed)
        d, w = 2*self.digit % (self.base-1), self.width
        if phase[w-1:w+1] != (d, d):
            raise ValueError("missing middle pair")
        return Family(self.base, self.schedule[1:]+"0", d, phase[:w-1]+phase[w+1:])

    def phases(self, k=0):
        a = self.word(k)
        for _ in self.schedule:
            yield a
            a = step(self.base, a)
        if a != self.word(k+self.schedule.count("1")):
            raise ValueError(("incorrect return", self.base))


def step(b, word):
    out, carry = [], 0
    for u, v in zip(word, reversed(word)):
        carry, x = divmod(u+v+carry, b)
        out.append(x)
    if carry:
        out.append(carry)
    return tuple(reversed(out))


def catalogue():
    rows = []
    for graph in json.loads((RESULTS/"period_three_languages.json").read_text()):
        path, d = shortest_path(graph)
        seed = tuple(x[3] for x in path)+tuple(x[0] for x in reversed(path))
        rows.append(Family(graph["base"], "001", d, seed))
    witnesses = json.loads((RESULTS/"one_run_additional_seeds.json").read_text())
    for report in ("short_periods_audit", "one_overflow_audit",
                   "lifted_one_overflow", "period_four_census"):
        witnesses.extend(json.loads((RESULTS/f"{report}.json").read_text())["witnesses"])
    for s in witnesses:
        rows.append(Family(s["base"], s["schedule"], s["digit"], tuple(s["seed"])))
    ax = json.loads((RESULTS/"base13_one_run.json").read_text())["seeds"]["AX"]
    rows.append(Family(13, "0010000101", 8, tuple(int(c, 13) for c in ax)))
    selected = {}
    for f in sorted(rows, key=lambda row: (row.base, row.width, row.digit)):
        selected.setdefault(f.base, f)
    return selected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", nargs="?", type=int, help="omit to list bases")
    parser.add_argument("-k", type=int, default=0, help="initial middle length")
    parser.add_argument("--phases", action="store_true", help="print all phases of a period")
    parser.add_argument("--short", action="store_true",
                        help="start at the trimmed phase one when growth is one")
    args = parser.parse_args()
    all_bases = catalogue()
    if args.base is None:
        print("base period growth common_width middle_digit")
        for b, f in all_bases.items():
            print(b, len(f.schedule), f.schedule.count("1"), f.width, f.digit)
    elif args.base not in all_bases or args.k < 0:
        parser.error("choose a listed base and k>=0")
    else:
        family = all_bases[args.base]
        if args.short:
            if family.schedule.count("1") != 1:
                parser.error("--short requires total growth one")
            family = family.shortened()
        words = list(family.phases(args.k))
        print(json.dumps(words if args.phases else words[0]))
