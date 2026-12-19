#!/usr/bin/env python3
"""Literal nonpalindromic entrances to the base-13 and base-197 identities."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FILE = ROOT / "results/odd_short_entries.json"


def value(b, word):
    n = 0
    for d in word:
        n = b*n+d
    return n


def advance(b, word):
    n = value(b, word)+value(b, reversed(word))
    out = []
    while n:
        n, digit = divmod(n, b)
        out.append(digit)
    return out[::-1]


def replay(b, word, steps):
    for i in range(steps):
        if word == word[::-1]:
            raise ValueError(f"base {b} palindrome at step {i}")
        word = advance(b, word)
    return word


def check_entry(row):
    b = row["base"]
    seed = row["digits"]
    if not seed or not seed[0] or not all(type(x) is int and 0 <= x < b for x in seed):
        raise ValueError("noncanonical seed")
    if b == 13:
        raw = json.loads((ROOT/"results/base13_one_run.json").read_text())
        ref = [int(c, 13) for c in raw["seeds"]["AX"]]
        intermediate = [int(c, 13) for c in (
            "15C63A13BC3400CC5949A54C9CBB1B7A6C4C0C8600860C839B2888892BA2800590"
            "C5900B50697C1ABCA0549A594C01042BC40A45B51")]
        width, digit, before, after = 101, 8, 15, 16
    elif b == 197:
        raw = json.loads((ROOT/"results/base197_one_run_audit.json").read_text())
        ref = next(r["digits"] for r in raw["seeds"] if r["bulk"] == 28)
        middle = replay(b, ref, 3)
        if middle[186:-186] != [28]*7:
            raise ValueError("expected seven central digits")
        intermediate = middle[:186]+middle[-186:]
        width, digit, before, after = 369, 28, 11, 15
    else:
        raise ValueError("base")
    if len(seed) != width or value(b, seed) != row["integer"]:
        raise ValueError("literal input")
    if replay(b, seed, before) != intermediate:
        raise ValueError("intermediate word")
    w = len(ref)//2
    if replay(b, intermediate, after) != ref[:w]+[digit]*2+ref[w:]:
        raise ValueError("failure to join the proved orbit")
    if (row["entrance_steps"], row["bulk"], row["k"]) != (before+after, digit, 2):
        raise ValueError("incorrect entrance data")
    return b, width, before+after


def verify():
    report = json.loads(FILE.read_text())
    rows = [check_entry(row) for row in report]
    if [r[0] for r in rows] != [13, 197]:
        raise ValueError("missing case")
    return rows


if __name__ == "__main__":
    for base, width, steps in verify():
        print("base", base, "width", width, "joins k=2 at step", steps)
