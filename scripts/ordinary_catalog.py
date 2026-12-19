#!/usr/bin/env python3
"""Index explicit ordinary families after checking the identities and seed entrances."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.proofs import certify_seed  # noqa: E402
from scripts import verify_ternary as ternary  # noqa: E402
from scripts.one_run_catalog import catalogue  # noqa: E402
from scripts.verify_paired_periods import read, verify_example  # noqa: E402
from scripts.verify_short_periods import check_seed  # noqa: E402

REPORT = ROOT/"results/ordinary_catalog.json"


def check(truth, why):
    if not truth:
        raise ValueError(why)


def digits(b, string):
    return tuple(int(c, b) for c in string)


def one_run(f):
    b = f.base
    bits = tuple(map(int, f.schedule))
    check_seed(b, bits, f.digit, list(f.seed))
    return f.seed, dict(proof="one_run", period=len(bits), growth=sum(bits), entry=0,
                        schedule=f.schedule, inserted_digit=f.digit,
                        reference="docs/ordinary-one-run-families.md")


def paired(b, cut, center):
    period = verify_example(b, cut, center)
    growth = cut["bits"].count("1")
    check(growth > 0 and not growth % 2, "positive paired growth")
    sample = center["example"]
    k = sample["first_k"]
    x, a, m, y = sample["phases"][0]
    seed = digits(b, x)+(a,)*k+digits(b, m)+(b-1-a,)*k+digits(b, y)
    entrance, note = 0, "docs/paired-periods.md"
    if b == 3 and seed == digits(b, ternary.SEED):
        ternary.verify()
        check(k == 0 and a == 0 and len(x) == len(y) == 7, "ternary padding")
        seed, k = digits(b, ternary.SHORT), 5
        entrance, note = 55, "docs/ternary-lychrel.md"
    return seed, dict(proof="paired", period=period, growth=growth, entry=entrance,
                      entry_parameter=k, schedule=cut["bits"], carries=cut["carries"],
                      center_parity=center["odd"], reference=note)


def published(row):
    b, n = row["base"], row["seed_decimal"]
    check(int(row["digits"], b) == n and row["digits"][0] != "0", "published digits")
    verified = certify_seed(n, b, row["pattern"])
    check(verified["status"] == "proved_by_symbolic_family"
          and verified["period"] == row["expected_period"], "published return")
    growth = sum(row["pattern"]["phases"][0]["growth_per_cycle"])
    return digits(b, row["digits"]), dict(proof="prior_affine", period=verified["period"],
                                         growth=growth, entry=verified["entry_step"],
                                         reference=row["source"])


def select(base=None):
    """Prefer one-run proofs, then the shortest displayed paired seed, then prior examples."""
    options = {}

    def store(b, candidate):
        seed, row = candidate
        check(seed and seed[0] and seed != seed[::-1]
              and all(type(d) is int and 0 <= d < b for d in seed), "canonical seed")
        check(row["growth"] > 0, "no growth")
        options.setdefault(b, []).append((tuple(seed), row))

    for b, family in catalogue().items():
        if base in (None, b):
            store(b, one_run(family))
    for case in read()["rows"]:
        b = case["base"]
        if base in (None, b):
            for cut in case["neutral"]:
                for center in cut["centers"]:
                    if "example" in center:
                        store(b, paired(b, cut, center))
    for row in json.loads((ROOT/"results/known_examples.json").read_bytes())["known_examples"]:
        if base in (None, row["base"]):
            store(row["base"], published(row))
    order = ("one_run", "paired", "prior_affine")
    for b, candidates in sorted(options.items()):
        seed, row = min(candidates, key=lambda item: (order.index(item[1]["proof"]),
                                                       len(item[0]), item[0], item[1]["period"]))
        key = ",".join(map(str, seed)).encode("ascii")
        yield dict(base=b, **row, length=len(seed), seed_sha256=sha256(key).hexdigest(),
                   checked_witnesses=len(candidates)), seed


def index():
    entries = [row for row, _ in select()]
    bases = [row["base"] for row in entries]
    check(bases == sorted(set(bases)), "base order or overlap")
    kinds = Counter(row["proof"] for row in entries)
    return dict(scope="One checked seed per listed base. No minimum, coverage or priority claim.",
                total=len(entries), odd=sum(b % 2 for b in bases), selected_by_proof=kinds,
                witnesses=sum(row["checked_witnesses"] for row in entries), entries=entries)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--base", type=int, help="show the checked seed as most-significant-first digits")
    args = parser.parse_args()
    if args.base is not None:
        selected = list(select(args.base))
        if not selected:
            parser.error("base is outside this finite index")
        row, seed = selected[0]
        check(row in json.loads(REPORT.read_bytes())["entries"], "different catalogue entry")
        print(json.dumps(dict(**row, digits=seed)))
    else:
        data = index()
        text = json.dumps(data, indent=2, sort_keys=True)+"\n"
        if args.write:
            REPORT.write_text(text)
        check(text == REPORT.read_text(), "ordinary catalogue differs")
        print("Verified", data["witnesses"], "witnesses in", data["total"], "bases,",
              data["odd"], "odd")
