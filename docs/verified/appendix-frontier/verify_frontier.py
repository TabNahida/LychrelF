#!/usr/bin/env python3
"""Replay period 48 with two independent C++20 temporal solvers."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.parent / "LychrelF-research-80d0a1ec44c8.zip"
DIGEST = "217fadb7cf6f78519edcbb788ce703eaf0719ce3555a79029c4e1e8da96ff8a2"
PENDING = "000101001010101001010011"*2
PAIR = ("one_run_frontiers", "audit_one_run_frontiers")


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def run(folder):
    check(digest(SOURCE) == DIGEST, "wrong source archive")
    with ZipFile(SOURCE) as z:
        for name in ["scripts/"+name+".cpp" for name in PAIR] + [
                "scripts/certify_one_run_frontiers.py", "scripts/__init__.py",
                "results/one_run_frontiers.json", "results/one_run_frontiers_audit.json"]:
            origin = SOURCE.stem+"/"+name
            if name.endswith("__init__.py") and origin not in z.namelist():
                continue
            dst = folder/name
            dst.parent.mkdir(exist_ok=True)
            dst.write_bytes(z.read(origin))
    sys.path.insert(0, str(folder))
    from scripts.certify_one_run_frontiers import audit_output, width
    scripts = folder/"scripts"
    flags = ["clang++", "-O3", "-std=c++20", "-DWIDE_CUT", "-Wall", "-Wextra"]
    forward, backward = [folder/file for file in PAIR]
    for binary in (forward, backward):
        subprocess.run(flags+[scripts/(binary.name+".cpp"), "-o", binary], check=True)

    def produce(*args, data=None):
        return subprocess.check_output(args, text=True, input=data, timeout=3600)

    primary, audit = [
        {r["growth"]: r for r in json.loads((folder/"results"/("one_run_frontiers"+s+".json"))
                                            .read_bytes())["rows"]
         if r["base"] == 10 and r["period"] == 48} for s in ("", "_audit")]
    check(primary.keys() == audit.keys() == {15, 18, 21}, "decimal cases")
    rows = []
    for growth, row in sorted(primary.items()):
        key = [10, 48, growth]
        print("Decimal", *key, flush=True)
        f = audit_output(produce(forward, *map(str, key)), 48, growth)
        check(all(row[k] == v for k, v in f.items()), "forward mismatch")
        data = produce(backward, data="10 48 %d\n" % growth)
        counts = list(map(int, data.split()))
        check(counts == key+[row["patterns"], audit[growth]["visited"]], "inverse mismatch")
        check(counts[3] == audit[growth]["patterns"], "schedule count")
        rows.append(dict(growth=growth, bits=width(*key), patterns=counts[3],
                         forward=row["expanded"], inverse=counts[4]))
        print("Matched", rows[-1], flush=True)
    print("Base six, two enumerations and two searches", flush=True)
    subset = ROOT/"six_subset.cpp"
    results = {}
    previous = None
    for mode in ("forward", "inverse"):
        binary, keys = folder/mode, folder/(mode+".bin")
        subprocess.run(flags+(["-DBACKWARDS"] if mode == "inverse" else [])+
                       ["-I", scripts, subset, "-o", binary], check=True)
        lines = produce(binary, keys).splitlines()
        check(lines[-1] == "Omitted "+PENDING, "remainder")
        fields = lines[-2].split()
        check(fields[:-1] == ["Complete", "7346561", "omitted", "1", "entries"], "coverage")
        results[mode] = int(fields[-1])
        raw = keys.read_bytes()
        check(len(raw) == 6*7346562, "key length")
        check(previous is None or previous == raw, "different necklace sets")
        previous = raw
        print(mode, lines[-2], flush=True)
    result = dict(base=6, growth=20, bits=width(6, 48, 20),
                  patterns=len(previous)//6, omitted=PENDING, excluded=7346561,
                  normalized_sha256=sha256(previous).hexdigest(), **results)
    print("Common schedule digest", result["normalized_sha256"], flush=True)
    return dict(period=48, decimal=rows, six=result, archive_sha256=DIGEST,
                sources={p.name: digest(p) for p in [Path(__file__), subset,
                         *(scripts/(n+".cpp") for n in PAIR)]})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        report = json.dumps(run(Path(tmp)), indent=2, sort_keys=True)+"\n"
    path = ROOT/"frontier.json"
    if args.write:
        path.write_text(report)
    check(path.read_text() == report, "report")
    print("All reported rows reproduced. One base-six necklace was deliberately set aside.")
