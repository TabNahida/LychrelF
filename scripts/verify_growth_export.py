#!/usr/bin/env python3
"""Locally rebuild the ordinary growth proof and check its exported terms with two kernels."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT/"results/growth_export.json"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
TARGETS = ["EndpointGrowth."+x for x in
           ("reset", "finite_walk", "length_growth", "band_example", "all_positive")]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
SOURCES = ("CodedLychrel", "EndpointGrowth")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def examine(export, corrupted):
    """Resolve the name table and damage only the last requested proof."""
    names, found, axioms, sort, changed = {0: ""}, [], [], None, 0
    with export.open("rb") as stream, corrupted.open("wb") as out:
        header = stream.readline()
        out.write(header)
        for line in stream:
            record = json.loads(line)
            if "in" in record:
                tag = record.get("str") or record["num"]
                prefix = names[tag["pre"]]
                name = str(tag.get("str", tag.get("i")))
                names[record["in"]] = prefix+"."+name if prefix else name
            if "sort" in record and sort is None:
                sort = record["ie"]
            if "axiom" in record:
                axioms.append(names[record["axiom"]["name"]])
            if "thm" in record:
                declaration = record["thm"]
                name = names[declaration["name"]]
                if name in TARGETS:
                    found.append(name)
                if name == TARGETS[-1]:
                    require(sort is not None and sort != declaration["value"], "missing sort")
                    declaration["value"] = sort
                    line = (json.dumps(record)+"\n").encode()
                    changed += 1
            out.write(line)
    require(changed == 1 and sorted(found) == sorted(TARGETS), "incomplete target list")
    require(sorted(axioms) == sorted(AXIOMS), "unexpected axiom")
    return json.loads(header)["meta"]


def verify(folder):
    prefix = subprocess.check_output(["lean", "+"+TOOLCHAIN, "--print-prefix"], text=True).strip()
    tools = Path(prefix)/"bin"
    env = dict(os.environ, LEAN_PATH=str(folder), LEAN_NUM_THREADS="2")

    def run(name, *args, reject=None, output=None):
        task = subprocess.run([tools/name, *args], text=True, env=env, cwd=folder,
                              stdout=output or subprocess.PIPE, stderr=subprocess.PIPE,
                              timeout=600)
        log = ((task.stdout or "")+task.stderr).strip()
        if reject:
            require(task.returncode > 0 and reject in log, name+" control failed\n"+log[:1000])
        else:
            require(task.returncode == 0, name+" failed\n"+log[:1000])
        return log

    hashes = {}
    for name in SOURCES:
        path = folder/(name+".lean")
        shutil.copyfile(ROOT/"formal"/path.name, path)
        hashes[path.name] = digest(path)
        checks = run("lean", "-o", name+".olean", path.name)
        require(run("leanchecker", "-v", name) == "replaying "+name, "module replay")
    require(checks.splitlines() == [f"'{key}' depends on axioms: [{', '.join(AXIOMS)}]"
                                    for key in TARGETS], "Lean axiom report")
    export = folder/"growth.ndjson"
    with export.open("wb") as stream:
        run("leanexport", "EndpointGrowth", "--", *TARGETS, output=stream)
    bad = folder/"corrupted.ndjson"
    header = examine(export, bad)
    require("Lean default kernel accepts the solution" in run("leanchecker", "--from-export", export),
            "kernel replay")
    statements = folder/"statements.txt"
    statements.touch()
    options = dict(export_file_path=export.name, permitted_axioms=AXIOMS,
                   unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                   pp_declars=TARGETS, pp_output_path=statements.name, print_success_message=True,
                   pp_options=dict(proofs=False, width=92))
    setup = folder/"nanoda.json"
    setup.write_text(json.dumps(options, indent=2)+"\n")
    message = run("nanoda_bin", setup)
    count = re.fullmatch(r"Checked (\d+) declarations with no errors", message)
    require(count, message)
    require(re.findall(r"^theorem ([\w.]+)", statements.read_text(), re.M) == TARGETS, "statements")
    control = folder/"negative.json"
    options.pop("pp_output_path")
    options.pop("pp_declars")
    control.write_text(json.dumps(dict(options, permitted_axioms=AXIOMS[:2])))
    run("nanoda_bin", control, reject='unpermitted axiom "Quot.sound"')
    control.write_text(json.dumps(dict(options, export_file_path=bad.name)))
    run("nanoda_bin", control, reject="assertion failed: self.def_eq")
    run("leanchecker", "--from-export", bad,
        reject="declaration type mismatch, 'EndpointGrowth.all_positive'")
    return dict(sources=hashes, toolchain=TOOLCHAIN, export=header, export_sha256=digest(export),
                targets=TARGETS, axioms=AXIOMS, nanoda=run("nanoda_bin", "--help").splitlines()[0],
                declarations_checked=int(count[1]), module_replay=list(SOURCES),
                accepted_by=["leanchecker", "nanoda_bin"],
                wrong_proof_rejected_by=["leanchecker", "nanoda_bin"],
                missing_permission_rejected_by=["nanoda_bin"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--keep", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        report = verify(folder)
        result = json.dumps(report, indent=2, sort_keys=True)+"\n"
        if args.write:
            REPORT.write_text(result)
        require(result == REPORT.read_text(), "saved growth export differs")
        if args.keep:
            args.keep.mkdir(parents=True, exist_ok=True)
            for name in ("growth.ndjson", "statements.txt", "nanoda.json"):
                shutil.copyfile(folder/name, args.keep/name)
    print("Growth proof verified with two kernels and negative controls", report["declarations_checked"])
