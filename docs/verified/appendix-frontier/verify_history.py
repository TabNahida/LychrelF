#!/usr/bin/env python3
"""Rebuild all 128 previously completed frontier cases below period 48."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT.parent / "LychrelF-research-80d0a1ec44c8.zip"
DIGEST = "217fadb7cf6f78519edcbb788ce703eaf0719ce3555a79029c4e1e8da96ff8a2"


def check(ok, why):
    if not ok:
        raise ValueError(why)


def run(tmp, mode, threads):
    check(sha256(SOURCE.read_bytes()).hexdigest() == DIGEST, "archive hash")
    with ZipFile(SOURCE) as z:
        for f in ["scripts/one_run_frontiers.cpp", "scripts/audit_one_run_frontiers.cpp",
                  "scripts/certify_one_run_frontiers.py", "scripts/verify_one_run_frontiers.py",
                  "results/one_run_frontiers.json", "results/one_run_frontiers_audit.json"]:
            out = tmp/f
            out.parent.mkdir(exist_ok=True)
            out.write_bytes(z.read(SOURCE.stem+"/"+f))
    sys.path.insert(0, str(tmp))
    from scripts import certify_one_run_frontiers as forward
    from scripts import verify_one_run_frontiers as backward
    fwd = json.loads(forward.REPORT.read_bytes())["rows"]
    bwd = json.loads(backward.REPORT.read_bytes())["rows"]
    keys = list(backward.primary())
    check(keys == [(b, p, g) for b, p, g, _ in forward.cases()], "pair coverage")
    rows = {key: (u, v) for key, u, v in zip(keys, fwd, bwd, strict=True) if key[1] < 48}
    check(len(rows) == 128, "row count")
    engines = [tmp/"basic", tmp/"wide"]
    for wide, exe in enumerate(engines):
        if mode == "forward":
            forward.compile_engine(forward.SOURCE, exe, wide)
        else:
            backward.compile_audit(exe, wide)
    env = dict(os.environ, OMP_NUM_THREADS=str(threads))
    result = []
    for key, (u, v) in sorted(rows.items(), key=lambda pair: -pair[1][0]["expanded"]):
        exe = engines[forward.width(*key) > 128]
        b, p, g = key
        print("Running", *key, flush=True)
        if mode == "forward":
            data = subprocess.check_output([exe, *map(str, key)], text=True, env=env)
            actual = forward.audit_output(data, p, g)
            check(all(u[k] == x for k, x in actual.items()), key)
            visits = actual["expanded"]
        else:
            data = subprocess.check_output([exe], input=f"{b} {p} {g}\n", text=True, env=env)
            info = list(map(int, data.split()))
            check(info == [b, p, g, u["patterns"], v["visited"]], key)
            visits = info[-1]
        check((v["base"], v["period"], v["growth"]) == key and
              v["patterns"] == u["patterns"], "pairing")
        print("Reproduced", *key, u["patterns"], visits, flush=True)
        result.append([b, p, g, u["patterns"], visits])
    for b in (6, 10):
        group = [r for r in result if r[0] == b]
        print("Base", b, "cases", len(group), "schedules", sum(r[3] for r in group),
              "entries", sum(r[4] for r in group))
    return dict(mode=mode, rows=sorted(result), archive_sha256=DIGEST,
                verifier_sha256=sha256(Path(__file__).read_bytes()).hexdigest())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("engine", choices=["forward", "inverse"])
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    check(args.threads > 0, "thread count")
    with tempfile.TemporaryDirectory() as folder:
        data = run(Path(folder), args.engine, args.threads)
    path = ROOT/("replay_"+args.engine+".json")
    if args.write:
        path.write_text(json.dumps(data, sort_keys=True, indent=2)+"\n")
    check(json.loads(path.read_bytes()) == data, "saved report")
    print("Verified 128 earlier rows with the", args.engine, "engine")
