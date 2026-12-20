#!/usr/bin/env python3
"""Match the entire schedule census and finish every deferred class in both directions."""
import argparse
from concurrent.futures import ThreadPoolExecutor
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


def complete(tmp, base, word):
    p, g = len(word), word.count("1")
    a = subprocess.check_output([tmp/"forward", str(base), str(p), str(g), word],
                                text=True).splitlines()
    title, n, active, work, good, depth = a[-1].split()
    check([title, n, active] == ["total", "1", "1"], "forward endpoint")
    check(len(a) == 1+int(int(work) >= 100000), "extra output")
    if len(a) == 2:
        check(a[0] == word+a[1][5:], "individual result")
    b, w, nr, steps = subprocess.check_output([tmp/"inverse", str(base), word],
                                              text=True).split()
    check(int(b) == base and w == word and int(nr) > 0, "inverse endpoint")
    check(int(steps) >= int(nr) and int(work) >= int(good) >= int(depth), "counts")
    print("Completed", base, word, work, good, depth, nr, steps, flush=True)
    return dict(base=base, word=word, growth=g, expanded=int(work), productive=int(good),
                depth=int(depth), roots=int(nr), visited=int(steps))


def run(tmp, jobs):
    check(digest(SOURCE) == DIGEST, "wrong archive")
    files = [Path(__file__), ROOT/"inverse_one.cpp", ROOT/"extend.cpp", ROOT/"verify_extension.py"]
    data = []
    for which in ("forward", "inverse"):
        path = ROOT/("extension_"+which+".json")
        report = json.loads(path.read_bytes())
        check(report["engine"] == which and report["source_sha256"] == DIGEST and
              report["wrapper"] == digest(ROOT/"extend.cpp") and
              report["verifier"] == digest(ROOT/"verify_extension.py"), "input")
        data.append(report["rows"])
        files.append(path)
    counts = {}
    missing = set()
    signature = ["base", "period", "growth", "schedules", "masks_sha256"]
    for (base, p, g), u, v in zip(CASES, *data, strict=True):
        check(all(u[k] == v[k] for k in signature), "schedule digest")
        check((u["base"], u["period"], u["growth"]) == (base, p, g), "row")
        counts[str(base)] = counts.get(str(base), 0)+u["schedules"]
        for row in (u, v):
            check(row["schedules"] == row["excluded"]+len(row["pending"]), "incomplete")
            for word in row["pending"]:
                check(len(word) == p and word.count("1") == g and word.endswith("1") and
                      set(word) == {"0", "1"}, "invalid word")
                check(all(word[::-1] >= (word[i:]+word[:i])[::-1] for i in range(p)), "rotation")
                missing.add((base, word))

    print("Matched", counts, "schedules, including", len(missing),
          "deferred rotation classes in the union", flush=True)
    with ZipFile(SOURCE) as z:
        for name in ["one_run_frontiers.cpp", "audit_one_run_frontiers.cpp"]:
            (tmp/name).write_bytes(z.read(SOURCE.stem+"/scripts/"+name))
    for which, file in [("forward", tmp/"one_run_frontiers.cpp"), ("inverse", files[1])]:
        subprocess.run(["clang++", "-std=c++20", "-O3", "-march=native", "-DWIDE_CUT",
                        "-Wall", "-Wextra", "-I", tmp, file, "-o", tmp/which], check=True)
    with ThreadPoolExecutor(jobs) as pool:
        result = list(pool.map(lambda k: complete(tmp, *k), sorted(missing)))
    check(len(result) == len(missing), "incomplete")
    return dict(files={p.name: digest(p) for p in files}, archive_sha256=DIGEST,
                excluded=counts, deferred_then_completed=result, unresolved=[])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        results = run(Path(tmp), args.jobs)
    path = ROOT/"residual.json"
    if args.write:
        path.write_text(json.dumps(results, sort_keys=True, indent=2)+"\n")
    check(json.loads(path.read_bytes()) == results, "reproduction")
    print("All rotation classes resolved with both solvers.")
