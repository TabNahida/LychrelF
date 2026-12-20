#!/usr/bin/env python3
"""Check the paired record matrices in Lean and Nanoda."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.35.0"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
MODULES = {
    "RecordAutomaton": [
        "RecordRank.reachable",
        "RecordRank.response"
    ],
    "RecordLanguage": [
        "RecordRank.after",
        "RecordRank.final_gap",
        "RecordRank.gap",
        "RecordRank.placement"
    ],
    "RecordPivots": [
        "RecordRank.independent"
    ],
    "RecordCuts": [
        "RecordRank.triangular",
        "RecordRank.count",
        "RecordRank.options",
        "RecordRank.spans",
        "RecordRank.probed",
        "RecordRank.basis"
    ],
    "RecordFibres": [
        "RecordRank.block_rule",
        "RecordRank.reduction",
        "RecordRank.lengths",
        "RecordRank.evaluated",
        "RecordRank.at_cut"
    ]
}
NAMES = sum(MODULES.values(), [])
CONTROLS = ["RecordRank.placement", "RecordRank.triangular", "RecordRank.at_cut"]
TERMS, CONFIG, STATEMENTS = FILES = ("paired.ndjson", "nanoda.json", "statements.txt")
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
            if "sort" in item and sort is None:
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


def audit(folder, bin_dir, saved):
    env = dict(os.environ, LEAN_PATH=str(folder), LEAN_NUM_THREADS="2")

    def run(name, *args, out=None, failure=None):
        proc = subprocess.run([bin_dir/name, *args], cwd=folder, env=env, text=True,
                              stdout=out or subprocess.PIPE, stderr=subprocess.PIPE, timeout=2400)
        log = ((proc.stdout or "")+proc.stderr).strip()
        if failure is None:
            check(proc.returncode == 0, name+": "+log[:1400])
        else:
            check(proc.returncode > 0 and failure in log, name+" negative control: "+log[:1400])
        return log

    for name in MODULES:
        shutil.copyfile(ROOT/(name+".lean"), folder/(name+".lean"))
    source_hashes = {p.name: digest(p) for p in sorted(folder.glob("*.lean"))}
    if saved:
        shutil.copyfile(ROOT/TERMS, folder/TERMS)
    else:
        for name in MODULES:
            print("Compiling", name, flush=True)
            msg = run("lean", "-o", name+".olean", name+".lean")
            check("warning:" not in msg and "sorryAx" not in msg, msg)
            if name in MODULES:
                def axiom_line(key):
                    if key == "RecordRank.triangular":
                        return f"'{key}' does not depend on any axioms"
                    if key in ("RecordRank.final_gap", "RecordRank.gap", "RecordRank.placement",
                               "RecordRank.block_rule"):
                        names = AXIOMS
                    else:
                        names = AXIOMS[::2]
                    return f"'{key}' depends on axioms: [{', '.join(names)}]"
                expected = [axiom_line(key) for key in MODULES[name]]
                check(msg.splitlines() == expected, msg)
            check(run("leanchecker", "-v", name) == "replaying "+name, name)
        with (folder/TERMS).open("wb") as stream:
            run("leanexport", "RecordFibres", "--", *NAMES, out=stream)

    cfg = dict(export_file_path=TERMS, permitted_axioms=AXIOMS,
               unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
               print_success_message=True, pp_declars=NAMES, pp_output_path=STATEMENTS,
               pp_options=dict(proofs=False, width=100))
    (folder/CONFIG).write_text(json.dumps(cfg, indent=2)+"\n")
    (folder/STATEMENTS).touch()
    head, edits = inspect(folder/TERMS)
    check("Lean default kernel accepts the solution" in run("leanchecker", "--from-export", TERMS),
          "Lean kernel")
    print("Lean export accepted", flush=True)
    msg = run("nanoda_bin", CONFIG)
    m = re.fullmatch(r"Checked (\d+) declarations with no errors", msg)
    check(m, msg)
    text = (folder/STATEMENTS).read_text()
    check(re.findall(r"^theorem (\w+(?:\.\w+)*)(?:\.\{u\})?\s", text, re.M) == NAMES, "theorem signatures")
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
        broken.write_bytes(original[:offset]+raw+original[offset+size:])
        run("leanchecker", "--from-export", broken.name, failure=f"declaration type mismatch, '{key}'")
        run("nanoda_bin", negative.name, failure="assertion failed: self.def_eq")
        print("Both kernels rejected damaged proof", key, flush=True)
    return dict(toolchain=TOOLCHAIN, nanoda=run("nanoda_bin", "--help").splitlines()[0],
                sources=source_hashes, axioms=AXIOMS,
                named_results=NAMES,
                declarations=int(m[1]), export=head,
                accepted_by=["leanchecker", "nanoda_bin"], damaged_rejected_by_both=CONTROLS,
                missing_axiom_rejected_by=["nanoda_bin"], verifier_sha256=digest(Path(__file__)),
                artifacts={name: digest(folder/name) for name in FILES})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--saved", action="store_true", help="replay saved proof terms")
    group.add_argument("--write", action="store_true", help="recreate exported files after a full build")
    args = p.parse_args()
    prefix = Path(subprocess.check_output(
        ["lean", "+"+TOOLCHAIN, "--print-prefix"], text=True).strip())
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        result = audit(folder, prefix/"bin", args.saved)
        (folder/REPORT).write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
        for name in (*FILES, REPORT):
            if args.write:
                shutil.copyfile(folder/name, ROOT/name)
            check(digest(folder/name) == digest(ROOT/name), name+" differs")
    print("Verified paired record matrices", "from saved export" if args.saved else "from source")


if __name__ == "__main__":
    main()
