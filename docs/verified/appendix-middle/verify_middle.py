#!/usr/bin/env python3
"""Check the first eleven decimal record classifications in Lean and Nanoda."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from hashlib import sha256
import json
import os
from pathlib import Path
import re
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
DEPENDENCIES = [
    "DecimalStep",
    "DecimalLayers",
    "DecimalObstruction",
    "DecimalTape",
    "DecimalRate",
    "DecimalResidues",
    "DecimalReturn",
    "DecimalColumn",
    "DecimalEdges",
    "DecimalRun"
]
ORBIT = ["DecimalTriple", "DecimalPrice", "DecimalCharge", "DecimalOrbit", "DecimalFees",
         "DecimalMirror", "DecimalVisits"]
EARLY = ["EarlyData","EarlyCost","EarlyCheck","EarlyTrace","EarlyForce","EarlyStream","EarlyQuartet","EarlyBurst","EarlyWide","EarlyNine","EarlyLocal","EarlyBand","EarlyEleven"]
MODULES = {
    "MidBasics": [
        "FourPhase.Middle.contributes",
        "FourPhase.Middle.back"
    ],
    "MidData": [],
    "MidCost": [
        "FourPhase.Middle.upper",
        "FourPhase.Middle.enumerated"
    ],
    "MidCheck": [
        "FourPhase.Middle.checked"
    ],
    "MidTime": [
        "FourPhase.Middle.exact_plan",
        "FourPhase.Middle.plans"
    ],
    "MidMachine": [
        "FourPhase.Middle.decode",
        "FourPhase.Middle.arc"
    ],
    "MidRead": [
        "FourPhase.Middle.read_top",
        "FourPhase.Middle.actual",
        "FourPhase.Middle.read_path"
    ],
    "MidWrite": [
        "FourPhase.Middle.write_path",
        "FourPhase.Middle.path_iff"
    ],
    "MidLanguage": [
        "FourPhase.Middle.Chart.project",
        "FourPhase.Middle.Chart.lift"
    ],
    "MidCharts": [
        "FourPhase.Middle.valid1",
        "FourPhase.Middle.valid2",
        "FourPhase.Middle.valid3",
        "FourPhase.Middle.valid4",
        "FourPhase.Middle.valid5",
        "FourPhase.Middle.valid6",
        "FourPhase.Middle.valid7",
        "FourPhase.Middle.valid8"
    ],
    "MidTile": [
        "FourPhase.Middle.from_blocks",
        "FourPhase.Middle.to_blocks"
    ],
    "MidSpacing": [
        "FourPhase.Middle.gaps",
        "FourPhase.Middle.spaced"
    ],
    "MidRecords": [
        "FourPhase.Middle.classification",
        "FourPhase.Middle.five_to_eight",
        "FourPhase.Middle.after_one"
    ],
    "MidRun": [
        "FourPhase.Middle.pair",
        "FourPhase.Middle.uninterrupted",
        "FourPhase.Middle.consecutive"
    ],
    "MidSummary": [
        "FourPhase.Middle.gap4",
        "FourPhase.Middle.nine_plus",
        "FourPhase.Middle.first_eleven",
        "FourPhase.Middle.all_positive"
    ]
}
NAMES = sum(MODULES.values(), [])
CONTROLS = ["FourPhase.Middle.checked", "FourPhase.Middle.valid6", "FourPhase.Middle.all_positive"]
TERMS, CONFIG, STATEMENTS = FILES = ("middle.ndjson", "nanoda.json", "statements.txt")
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


def audit(folder, bin_dir, proof, saved):
    env = dict(os.environ, LEAN_PATH=str(folder), LEAN_NUM_THREADS="4")

    def run(name, *args, out=None, failure=None):
        proc = subprocess.run([bin_dir/name, *args], cwd=folder, env=env, text=True,
                              stdout=out or subprocess.PIPE, stderr=subprocess.PIPE, timeout=43200)
        log = ((proc.stdout or "")+proc.stderr).strip()
        if failure is None:
            check(proc.returncode == 0, name+": "+log[:1400])
        else:
            check(proc.returncode > 0 and failure in log, name+" negative control: "+log[:1400])
        return log

    check(digest(proof) == PROOF_SHA, "wrong proof archive")
    with ZipFile(proof) as z:
        for name in IMPORTS:
            path = folder / (name+".lean")
            path.write_bytes(z.read(PROOF.stem+"/formal/"+path.name))
    previous = ROOT.parent / "appendix-decimal"
    hashes = json.loads((previous/"formal_audit.json").read_bytes())["sources"]
    for name in DEPENDENCIES:
        src = previous/(name+".lean")
        check(digest(src) == hashes[src.name], name)
        shutil.copyfile(src, folder/src.name)
    orbit = ROOT.parent / "appendix-orbit"
    hashes = json.loads((orbit/"formal_audit.json").read_bytes())["sources"]
    for name in ORBIT:
        src = orbit/(name+".lean")
        check(digest(src) == hashes[src.name], name)
        shutil.copyfile(src, folder/src.name)
    shutil.copyfile(ROOT.parent/"appendix-density"/"DecimalPrefix.lean", folder/"DecimalPrefix.lean")
    for name in EARLY:
        src = ROOT.parent/"appendix-early"/(name+".lean")
        shutil.copyfile(src, folder/src.name)
    for name in MODULES:
        shutil.copyfile(ROOT/(name+".lean"), folder/(name+".lean"))
    source_hashes = {p.name: digest(p) for p in sorted(folder.glob("*.lean"))}
    if saved:
        shutil.copyfile(ROOT/TERMS, folder/TERMS)
    else:
        for name in IMPORTS+DEPENDENCIES+ORBIT+["DecimalPrefix"]+EARLY+list(MODULES):
            print("Compiling", name, flush=True)
            msg = run("lean", "-o", name+".olean", name+".lean")
            check("warning:" not in msg and "sorryAx" not in msg, msg)
            if name in MODULES:
                def axiom_line(key):
                    short = key.split(".")[-1]
                    if short in {"contributes", "back", "checked", "project", "from_blocks"} or short.startswith("valid"):
                        names = AXIOMS[::2]
                    else:
                        names = AXIOMS
                    return f"'{key}' depends on axioms: [{', '.join(names)}]"
                expected = [axiom_line(key) for key in MODULES[name]]
                check(msg.splitlines() == expected, msg)
            check(run("leanchecker", "-v", name) == "replaying "+name, name)
        with (folder/TERMS).open("wb") as stream:
            run("leanexport", "MidSummary", "--", *NAMES, out=stream)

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
        # Require a type error at the named result, keeping the full stream.
        broken.write_bytes(original[:offset]+raw+original[offset+size:])
        run("leanchecker", "--from-export", broken.name, failure=f"declaration type mismatch, '{key}'")
        run("nanoda_bin", negative.name, failure="assertion failed: self.def_eq")
        print("Both kernels rejected damaged proof", key, flush=True)
    return dict(toolchain=TOOLCHAIN, nanoda=run("nanoda_bin", "--help").splitlines()[0],
                dependencies_archive_sha256=PROOF_SHA, sources=source_hashes, axioms=AXIOMS,
                named_results=NAMES,
                declarations=int(m[1]), export=head,
                accepted_by=["leanchecker", "nanoda_bin"], damaged_rejected_by_both=CONTROLS,
                missing_axiom_rejected_by=["nanoda_bin"], verifier_sha256=digest(Path(__file__)),
                artifacts={name: digest(folder/name) for name in FILES})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--proof", type=Path, default=PROOF)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--saved", action="store_true", help="replay saved proof terms")
    group.add_argument("--write", action="store_true", help="recreate exported files after a full build")
    p.add_argument("--work", type=Path, help="keep a fresh build directory for inspection")
    args = p.parse_args()
    prefix = Path(subprocess.check_output(
        ["lean", "+"+TOOLCHAIN, "--print-prefix"], text=True).strip())
    if args.work:
        args.work = args.work.resolve()
        args.work.mkdir()
    with (nullcontext(args.work) if args.work else tempfile.TemporaryDirectory()) as tmp:
        folder = Path(tmp)
        result = audit(folder, prefix/"bin", args.proof, args.saved)
        (folder/REPORT).write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
        for name in (*FILES, REPORT):
            if args.write:
                shutil.copyfile(folder/name, ROOT/name)
            check(digest(folder/name) == digest(ROOT/name), name+" differs")
    print("Verified first eleven decimal record classifications", "from saved export" if args.saved else "from source")


if __name__ == "__main__":
    main()
