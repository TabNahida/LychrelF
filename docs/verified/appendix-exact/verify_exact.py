#!/usr/bin/env python3
"""Check the decimal equality schedule in Lean and Nanoda."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
PROOF = ROOT.parent / "LychrelF-proofs-825bf77add70.zip"
PROOF_SHA = "85561668301edf4e1235db579340f48a99d9e4c4aad73b3c36a70531a64fb12f"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
IMPORTS = ["CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary"]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
SUPPORT = {
    "early": [
        "EarlyData",
        "EarlyCost",
        "EarlyCheck",
        "EarlyTrace",
        "EarlyForce",
        "EarlyStream",
        "EarlyQuartet"
    ],
    "middle": [
        "MidBasics",
        "MidData",
        "MidCost",
        "MidCheck",
        "MidTime",
        "MidMachine",
        "MidRead",
        "MidWrite"
    ],
    "strip": [
        "StripBounds",
        "StripRow",
        "StripProbe",
        "StripProgram",
        "StripBridge",
        "StripPieces",
        "StripPaths",
        "StripTrail",
        "StripWords",
        "StripFill",
        "StripReduce",
        "StripPart2",
        "StripPart0",
        "StripPart1",
        "StripFinal"
    ]
}
MODULES = {
    "ExactBytes": [
        "FourPhase.Prefix.Exacts.rounded",
        "FourPhase.Prefix.Exacts.quick",
        "FourPhase.Prefix.Exacts.simultaneous",
        "FourPhase.Prefix.Exacts.down",
        "FourPhase.Prefix.Exacts.plus"
    ],
    "ExactSound": [
        "FourPhase.Prefix.Exacts.charged",
        "FourPhase.Prefix.Exacts.grow_exact",
        "FourPhase.Prefix.Exacts.projected",
        "FourPhase.Prefix.Exacts.refine"
    ],
    "ExactClock": [
        "FourPhase.Prefix.Exacts.charge",
        "FourPhase.Prefix.Exacts.shift_hits",
        "FourPhase.Prefix.Exacts.clock",
        "FourPhase.Prefix.Exacts.lower"
    ],
    "ExactZero": [
        "FourPhase.Prefix.Exacts.virtual_leaf",
        "FourPhase.Prefix.Exacts.virtual"
    ],
    "ExactTrack": [
        "FourPhase.Prefix.Exacts.full",
        "FourPhase.Prefix.Exacts.route_ok",
        "FourPhase.Prefix.Exacts.force",
        "FourPhase.Prefix.Exacts.tight"
    ],
    "ExactCheck": [
        "FourPhase.Prefix.Exacts.checked"
    ],
    "ExactRecords": [
        "FourPhase.Prefix.Exacts.classification",
        "FourPhase.Prefix.Exacts.strict_schedule",
        "FourPhase.Prefix.Exacts.events",
        "FourPhase.Prefix.Exacts.positive_events"
    ]
}
NAMES = sum(MODULES.values(), [])
CONTROLS = ["FourPhase.Prefix.Exacts.rounded", "FourPhase.Prefix.Exacts.grow_exact", "FourPhase.Prefix.Exacts.full"]
TERMS, CONFIG, STATEMENTS = FILES = ("exact.ndjson", "nanoda.json", "statements.txt")
REPORT = "formal_audit.json"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inspect(path):
    symbols, changed, axioms = {0: ""}, {}, []
    sort = None
    with path.open("rb") as stream:
        header = json.loads(stream.readline())["meta"]
        while True:
            off = stream.tell()
            line = stream.readline()
            if not line:
                break
            item = json.loads(line)
            if "in" in item:
                entry = item.get("str") or item["num"]
                before = symbols[entry["pre"]]
                label = str(entry.get("str", entry.get("i")))
                symbols[item["in"]] = before+"."+label if before else label
            if item.get("sort") == 0 and sort is None:
                sort = item["ie"]
            if "axiom" in item:
                axioms.append(symbols[item["axiom"]["name"]])
            if "thm" in item:
                thm = item["thm"]
                name = symbols[thm["name"]]
                if name in NAMES:
                    check(name not in changed and sort not in (None, thm["value"]), name)
                    thm["value"] = sort
                    edit = (json.dumps(item, separators=(",", ":"))+"\n").encode()
                    changed[name] = off, len(line), edit
    check(sorted(axioms) == sorted(AXIOMS), "unexpected axioms")
    check(set(changed) == set(NAMES), "incorrect theorem list")
    return header, changed


def audit(folder, bin_dir, proof, saved, jobs, reuse):
    env = dict(os.environ, LEAN_PATH=str(folder), LEAN_NUM_THREADS="4")

    def run(name, *args, out=None, failure=None):
        proc = subprocess.run([bin_dir/name, *args], cwd=folder, env=env, text=True,
                              stdout=out or subprocess.PIPE, stderr=subprocess.PIPE, timeout=64800)
        log = ((proc.stdout or "")+proc.stderr).strip()
        if failure is None:
            check(proc.returncode == 0, name+": "+log[:1400])
        else:
            check(proc.returncode > 0 and failure in log, name+" negative control: "+log[:1400])
        return log

    stages = runpy.run_path(str(ROOT/"build_table.py"))
    if not saved and not reuse:
        stages["build"](folder, proof, jobs, bin_dir)
    if reuse:
        with tempfile.TemporaryDirectory() as tmp:
            expected = stages["materialize"](Path(tmp),proof)
        record = json.loads((folder/stages["RECORD"]).read_bytes())
        check(record["sources"] == expected and
              record["verifier_sha256"] == digest(ROOT/"build_table.py") and
              all(digest(folder/file)==sha for file,sha in expected.items()),
              "wrong table build")
    elif saved:
        stages["materialize"](folder,proof)
    for plugin, names in SUPPORT.items():
        for name in names:
            source = ROOT.parent/("appendix-"+plugin)/(name+".lean")
            shutil.copyfile(source, folder/source.name)
    for name in MODULES:
        if name != "ExactCheck":
            shutil.copyfile(ROOT/(name+".lean"), folder/(name+".lean"))
    source_hashes = {p.name: digest(p) for p in sorted(folder.glob("*.lean"))}
    if saved:
        shutil.copyfile(ROOT/TERMS, folder/TERMS)
    else:
        pieces = SUPPORT["early"]+SUPPORT["middle"]
        pieces += [x for x in MODULES if x not in {"ExactCheck", "ExactRecords"}]
        for name in pieces+SUPPORT["strip"]+["ExactRecords"]:
            print("Compiling", name, flush=True)
            msg = run("lean", "-o", name+".olean", name+".lean")
            check("warning:" not in msg and "sorryAx" not in msg, msg)
            if name in MODULES:
                def axiom_line(key):
                    if key.endswith(".route_ok"):
                        return f"'{key}' does not depend on any axioms"
                    if key.endswith(".shift_hits"):
                        names = AXIOMS[:1]
                    elif key.split(".")[-1] in {"rounded"}:
                        names = AXIOMS[::2]
                    else:
                        names = AXIOMS
                    return f"'{key}' depends on axioms: [{', '.join(names)}]"
                expected = [axiom_line(key) for key in MODULES[name]]
                check(msg.splitlines() == expected, msg)
            if not name.startswith("StripPart"):
                check(run("leanchecker", "-v", name) == "replaying "+name, name)
        print("Exporting", len(NAMES), "targets", flush=True)
        with (folder/TERMS).open("wb") as stream:
            run("leanexport", "ExactRecords", "--", *NAMES, out=stream)

    cfg = dict(export_file_path=TERMS, permitted_axioms=AXIOMS,
               unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
               print_success_message=True, pp_declars=NAMES, pp_output_path=STATEMENTS,
               pp_options=dict(proofs=False, width=100))
    (folder/CONFIG).write_text(json.dumps(cfg, indent=2)+"\n")
    (folder/STATEMENTS).touch()
    head, edits = inspect(folder/TERMS)
    print("Replaying complete terms in both kernels", flush=True)
    with ThreadPoolExecutor(2) as pool:
        other = pool.submit(run, "nanoda_bin", CONFIG)
        check("Lean default kernel accepts the solution" in run("leanchecker", "--from-export", TERMS),
              "Lean kernel")
        print("Lean export accepted", flush=True)
        msg = other.result()
    m = re.fullmatch(r"Checked (\d+) declarations with no errors", msg)
    check(m, msg)
    text = (folder/STATEMENTS).read_text()
    check(re.findall(r"^theorem ([\w.]+)", text, re.M) == NAMES, "theorem signatures")
    print("Both kernels accepted", len(NAMES), "targets and", m[1], "declarations", flush=True)
    original = (folder/TERMS).read_bytes()
    cfg.pop("pp_declars")
    cfg.pop("pp_output_path")
    negative = folder/"control.json"
    negative.write_text(json.dumps(dict(cfg, permitted_axioms=AXIOMS[:2])))
    run("nanoda_bin", negative.name, failure='unpermitted axiom "Quot.sound"')
    broken = folder/"invalid.ndjson"
    negative.write_text(json.dumps(dict(cfg, export_file_path=broken.name)))
    for key in CONTROLS:
        offset, size, raw = edits[key]
        # Each control is a dependency-closed prefix through the tested
        # declaration. Require both kernels to accept the untouched prefix
        # before changing just the proof term. The full positive export
        # above is never truncated.
        intact = folder/"intact.ndjson"
        intact.write_bytes(original[:offset+size])
        positive = folder/"intact.json"
        positive.write_text(json.dumps(dict(cfg, export_file_path=intact.name, pp_declars=[key],
                                             pp_output_path="intact.txt")))
        (folder/"intact.txt").touch()
        check("Lean default kernel accepts the solution" in
              run("leanchecker", "--from-export", intact.name), "valid control prefix")
        check(re.fullmatch(r"Checked (\d+) declarations with no errors",
                           run("nanoda_bin", positive.name)), "valid control prefix")
        broken.write_bytes(original[:offset]+raw)
        run("leanchecker", "--from-export", broken.name, failure=f"declaration type mismatch, '{key}'")
        run("nanoda_bin", negative.name, failure="assertion failed: self.def_eq")
        print("Both kernels rejected damaged proof", key, flush=True)
    return dict(toolchain=TOOLCHAIN, nanoda=run("nanoda_bin", "--help").splitlines()[0],
                dependencies_archive_sha256=PROOF_SHA, sources=source_hashes, axioms=AXIOMS,
                named_results=NAMES,
                declarations=int(m[1]), export=head,
                accepted_by=["leanchecker", "nanoda_bin"], damaged_rejected_by_both=CONTROLS,
                intact_prefixes_accepted_by_both=CONTROLS,
                missing_axiom_rejected_by=["nanoda_bin"], verifier_sha256=digest(Path(__file__)),
                table_builder_sha256=digest(ROOT/"build_table.py"),
                artifacts={name: digest(folder/name) for name in FILES})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--proof", type=Path, default=PROOF)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--saved", action="store_true", help="replay saved proof terms")
    group.add_argument("--write", action="store_true", help="recreate exported files after a full build")
    p.add_argument("--work", type=Path, help="keep a fresh build directory for inspection")
    p.add_argument("--use-table", action="store_true", help="use --work from build_table.py")
    p.add_argument("--jobs", type=int, default=4)
    args = p.parse_args()
    check(not args.use_table or (args.work and not args.saved), "need a table build path")
    prefix = Path(subprocess.check_output(
        ["lean", "+"+TOOLCHAIN, "--print-prefix"], text=True).strip())
    if args.work:
        args.work = args.work.resolve()
        args.work.mkdir(exist_ok=args.use_table)
    with (nullcontext(args.work) if args.work else tempfile.TemporaryDirectory()) as tmp:
        folder = Path(tmp)
        result = audit(folder, prefix/"bin", args.proof, args.saved, args.jobs, args.use_table)
        (folder/REPORT).write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
        for name in (*FILES, REPORT):
            if args.write:
                shutil.copyfile(folder/name, ROOT/name)
            check(digest(folder/name) == digest(ROOT/name), name+" differs")
    print("Verified decimal equality schedule", "from saved export" if args.saved else "from source")


if __name__ == "__main__":
    main()
