#!/usr/bin/env python3
"""Replay one direction of the period-50 and period-52 frontier searches."""
import argparse
from hashlib import file_digest
import json
from pathlib import Path
import subprocess
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.parent/"LychrelF-research-80d0a1ec44c8.zip"
DIGEST = "217fadb7cf6f78519edcbb788ce703eaf0719ce3555a79029c4e1e8da96ff8a2"
CASES = [(6, 52, g) for g in (20, 25)] + [
    (10, 50, g) for g in (13, 14, 15, 16, 25, 24, 23, 22, 21, 17, 18, 20, 19)]


def digest(p):
    with p.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def check(ok, why):
    if not ok:
        raise ValueError(why)


def run(tmp, direction):
    check(digest(SOURCE) == DIGEST, "wrong archive")
    src = ROOT/"extend.cpp"
    exe, raw = tmp/"extended", tmp/"masks.bin"
    name = ("audit_" if direction == "inverse" else "")+"one_run_frontiers.cpp"
    with ZipFile(SOURCE) as z:
        (tmp/name).write_bytes(z.read(SOURCE.stem+"/scripts/"+name))
    flags = ["-DINVERSE"] if direction == "inverse" else []
    subprocess.run(["clang++", "-std=c++20", "-O3", "-march=native", "-DWIDE_CUT", "-Wall",
                    "-Wextra", *flags, "-I", tmp, src, "-o", exe], check=True)
    rows = []
    for key in CASES:
        print("Starting", *key, flush=True)
        lines = subprocess.check_output([exe, *map(str, key), raw], text=True).splitlines()
        b, p, g = key
        head, *items = lines[-1].split()
        check(head == "Row", lines[-1])
        x, y, z, n, done, omitted, visited, depth = map(int, items)
        check((x, y, z) == key and n == done+omitted and n > 0, "schedule counts")
        check(raw.stat().st_size == 8*n, "incomplete mask file")
        missing = {}
        for entry in lines[:-1]:
            label, word, v, d = entry.split()
            check(label == "Pending" and len(word) == p and word.count("1") == g and
                  set(word) <= {"0", "1"} and word not in missing, entry)
            missing[word] = [int(v), int(d)]
            print(entry, flush=True)
        check(len(missing) == omitted, "missing cases")
        rows.append(dict(base=b, period=p, growth=g, schedules=n, excluded=done,
                         pending=missing, visited=visited, max_depth=depth,
                         masks_sha256=digest(raw)))
        print(lines[-1], rows[-1]["masks_sha256"], flush=True)
    return dict(engine=direction, source_sha256=DIGEST, wrapper=digest(src),
                verifier=digest(Path(__file__)), rows=rows)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("direction", choices=["forward", "inverse"])
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        data = run(Path(tmp), args.direction)
    file = ROOT/("extension_"+args.direction+".json")
    if args.write:
        file.write_text(json.dumps(data, sort_keys=True, indent=2)+"\n")
    check(data == json.loads(file.read_bytes()), "reproduction")
    print("Verified", len(CASES), "rows and their explicit remainder.")
