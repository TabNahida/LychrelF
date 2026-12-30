"""Prove a 353-step exclusion from 75 sums, including the end of the 196 guard.

Only --verify replays all transitions independently in Python and expands the
old price tree. No large decimal trajectory is needed for this local proof.
"""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_delay as delay, decimal_guard_100m as g  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_reach.json"
db = g.db
LOCAL = g.Plan(0, 0, 0, 340, 65536, 0)
CODE, CENTER = "6648576112AGD6099", "2"


def source():
    data = json.loads(g.REPORT.read_text())
    start = data["second"]["checkpoint"]
    check(start["step"]+LOCAL.extra == data["second"]["steps"]
          and start["fixed_pairs"] == 75 and len(start["ends"]) == 150
          and start["segments"][-1]["integer_sha256"] == data["second"]["integer_sha256"],
          "guard link")
    return data["through"], start["ends"]


def read(seed):
    proc = subprocess.run([db.ENGINE/"decimal_reach"], text=True, capture_output=True,
                          input=seed+"\n", check=True)
    growth, first, fixed, *body = proc.stdout.splitlines()
    tag, sums, count, work, layers = fixed.split()
    check(tag == "fixed" and len(sums) == 5 and growth.startswith("growth ")
          and first.startswith("first "), "bad fields")
    count = int(count)
    tails = sorted(body[:count])
    check(count > 0 and all(len(v) == 12 for v in tails) and len(set(tails)) == count,
          "bad tails")
    steps, prices = [], {}
    for line in body[count:]:
        tag, a, b, *rest = line.split()
        if tag == "step":
            hits, = rest
            steps.append([int(a), int(b), int(hits)])
        else:
            check(not rest and tag == "prefix" and len(a) == 8 and a not in prices, "bad prefix")
            prices[a] = int(b)
    check([x[0] for x in steps] == list(range(1, 15)) and steps[0][1] == count
          and not any(x[2] for x in steps[:-1]) and steps[-1][2] > 0
          and sum(prices.values()) == steps[-1][1], "bad growth")
    return (growth[7:], first[6:], sums, int(work), int(layers)), tails, steps, prices


def start_replay(folder, seed, info, tails):
    """Recheck all first 340 steps of the small reference and the tail set."""
    growth, first, sums, work, layers = info
    stats = g.second(folder, LOCAL, seed, 75)
    cuts, txt = folder/"tail.cuts", folder/"reference.txt"
    trace = g.literal("decimal_orbit", seed, LOCAL.extra, cuts)
    check(trace == g.orbit.direct(seed, LOCAL.extra), "different integer transcript")
    a, b, end, _ = g.orbit.parse(trace, LOCAL.extra, seed=seed)
    check(growth == a and first == b[1:] and
          sums == delay.encode(int(end[i])+int(end[-1-i]) for i in range(5)),
          "different endpoint")
    txt.write_text(trace)
    raw = db.run("audit_decimal_guard", cuts, txt, 75, LOCAL.extra, LOCAL.tail_cap,
                 "--width", len(seed), "--tails")
    row, *other = raw.splitlines()
    check(stats == tuple(map(int, row.split())) == (340, len(end), 5, work, layers)
          and sorted(other) == tails, "different tail sets")


def images(q):
    """Use whole base-ten polynomials for both possible inward carries."""
    high, low = 0, 0
    for x in q:
        high = high*10+x
    for x in reversed(q):
        low = low*10+x
    n = len(q)
    lo = str(low % 10**n).zfill(n)[::-1]
    for bit in (0, 1):
        hi = str(high+bit)[:n]
        yield bytes(ord(x)+ord(y)-96 for x, y in zip(hi, lo, strict=True)), hi == lo


def advance(states, last=False):
    nxt, hits = set(), 0
    for q in states:
        for word, equal in images(q):
            hits += equal
            if not last:
                nxt.add(word)
    return nxt, hits


def complete(sums, tails, steps, prefixes):
    states = {delay.decode(sums+t) for t in tails}
    for i, count, expected in steps:
        check(count == len(states), "state count")
        if i == 14:
            check(Counter(delay.encode(q[:8]) for q in states) == prefixes, "price prefixes")
        states, hits = advance(states, last=i == 14)
        check(hits == expected, "pair equality")


def leaf_prices(data, prefixes):
    prices = {w: db.prefix_price(data, delay.decode(w)) for w in sorted(prefixes)}
    check(max(prices.values()) == 43, "endpoint price")
    return prices


def audit_prices(folder, prefixes):
    raw, price = folder/"hints.bin", folder/"tree.bin"
    known = json.loads((db.RESULT/"density.json").read_text())
    check(db.digest(db.XZ) == known["archive"], "archive")
    db.expand(db.XZ, raw)
    db.reduce_tree("unpack", 11, raw, price)
    check(db.digest(price) == {k: known[k] for k in ("sha256", "bytes")}, "tree")
    return leaf_prices(price.read_bytes(), prefixes)


def result(through, seed, info, tails, steps, prefixes, prices):
    sums = info[2]
    check(CODE.startswith(sums) and CODE[5:] in tails, "missing sharp example")
    start, end = delay.witness(delay.decode(CODE), CENTER, 14)
    split = [int(seed[i])+int(seed[-1-i]) for i in range(75)]
    count = 1
    for i, q in enumerate(split):
        count *= min(19-q, q+int(i > 0))
    check(set(prefixes) == set(prices) and max(prices.values()) == 43, "price report")
    return dict(step=through-LOCAL.extra, prescribed=delay.encode(split), splits=count,
                common_steps=LOCAL.extra, fixed=sums, tails=len(tails), tested=info[3],
                tail_sha256=g.orbit.digest("\n".join(tails)+"\n"),
                columns=["step", "inputs", "matching_choices"], comparison=steps,
                future=[dict(word=w, count=prefixes[w], price=prices[w]) for w in sorted(prices)],
                guaranteed=through+13, intercept=23*43+22,
                local_limit=dict(word=CODE, center=CENTER, integer=start, hit=end))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--verify", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    check(not args.write or args.verify, "must run the independent check before writing")
    through, seed = source()
    info, tails, steps, prefixes = read(seed)
    with TemporaryDirectory() as d:
        start_replay(Path(d), seed, info, tails)
        if args.verify:
            print("Replaying both high carries on all 17 sums.", flush=True)
            complete(info[2], tails, steps, prefixes)
            prices = audit_prices(Path(d), prefixes)
        else:
            prices = {x["word"]: x["price"] for x in json.loads(REPORT.read_text())["future"]}
    data = result(through, seed, info, tails, steps, prefixes, prices)
    store(REPORT, data, args.write)
    print("No palindrome through", data["guaranteed"], "for the guard family.")


if __name__ == "__main__":
    main()
