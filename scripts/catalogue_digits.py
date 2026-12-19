#!/usr/bin/env python3
"""Read canonical seeds from a plain-text export, or build it from the full research tree."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT/"results/ordinary_catalog.json"


def check(test, why):
    if not test:
        raise ValueError(why)


def export():
    sys.path.insert(0, str(ROOT))
    from scripts.ordinary_catalog import select

    rows = list(select())
    data = json.loads(INDEX.read_bytes())
    check([row for row, _ in rows] == data["entries"], "catalogue record differs")
    return b"".join((str(row["base"])+"\t"+",".join(map(str, digits))+"\n").encode("ascii")
                    for row, digits in rows)


def verify(raw):
    data = json.loads(INDEX.read_bytes())
    rows = raw.split(b"\n")
    check(len(rows) == len(data["entries"])+1 and rows[-1] == b"", "row count or final newline")
    seeds = {}
    for line, row in zip(rows, data["entries"]):
        b = row["base"]
        tag, digits = line.split(b"\t")
        check(int(tag) == b and tag == str(b).encode() and b not in seeds, "base mismatch")
        check(sha256(digits).hexdigest() == row["seed_sha256"], f"seed mismatch in base {b}")
        ds = tuple(map(int, digits.split(b",")))
        check(len(ds) == row["length"] and ds[0] and ds != ds[::-1] and all(0 <= d < b for d in ds),
              "invalid digits")
        seeds[b] = ds
    return seeds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("--make", action="store_true", help="requires the full research tree")
    parser.add_argument("--base", type=int)
    args = parser.parse_args()
    raw = export() if args.make else args.file.read_bytes()
    seeds = verify(raw)
    if args.make:
        args.file.parent.mkdir(parents=True, exist_ok=True)
        args.file.write_bytes(raw)
    if args.base is None:
        print("Verified", len(seeds), "seeds with", sum(map(len, seeds.values())), "digits")
    elif args.base in seeds:
        print(",".join(map(str, seeds[args.base])))
    else:
        parser.error("base outside the catalogue")


if __name__ == "__main__":
    main()
