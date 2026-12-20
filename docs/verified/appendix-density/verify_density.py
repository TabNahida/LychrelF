#!/usr/bin/env python3
"""Check the sharp bounds on decimal visits in Lean and Nanoda."""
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
MODULES = {
    "DecimalPrefix": [
        "FourPhase.Prefix.high_all",
        "FourPhase.Prefix.exact_sweep",
        "FourPhase.Prefix.actual"
    ],
    "DecimalTree": [],
    "DecimalNumeric": [],
    "DecimalPacked": [
        "FourPhase.Prefix.Numeric.pack",
        "FourPhase.Prefix.Numeric.lower",
        "FourPhase.Prefix.Numeric.high_word",
        "FourPhase.Prefix.Numeric.sound_cell"
    ],
    "DecimalWeights": [
        "FourPhase.Prefix.Numeric.refine",
        "FourPhase.Prefix.Numeric.charge",
        "FourPhase.Prefix.Numeric.telescope",
        "FourPhase.Prefix.Numeric.frequency"
    ],
    "DecimalGlue": [],
    "CardsEight": [],
    "CheckEight": [
        "FourPhase.Prefix.Numeric.CardsEight.checked"
    ],
    "CardsThree": [],
    "CheckThree": [
        "FourPhase.Prefix.Numeric.CardsThree.checked"
    ],
    "DecimalEnvelope": [
        "FourPhase.Prefix.Numeric.leading_hits",
        "FourPhase.Prefix.Numeric.quick",
        "FourPhase.Prefix.Numeric.envelope"
    ],
    "CardsSix": [],
    "CheckSix": [
        "FourPhase.Prefix.Numeric.CardsSix.checked"
    ],
    "DecimalMaximum": [
        "FourPhase.Prefix.Numeric.consecutive",
        "FourPhase.Prefix.Numeric.nineteen",
        "FourPhase.Prefix.Numeric.sixth",
        "FourPhase.Prefix.Numeric.window",
        "FourPhase.Prefix.Numeric.classification",
        "FourPhase.Prefix.Numeric.attained",
        "FourPhase.Prefix.Numeric.strict_196"
    ]
}
NAMES = sum(MODULES.values(), [])
CONTROLS = ["FourPhase.Prefix.Numeric.sound_cell", "FourPhase.Prefix.Numeric.CardsEight.checked",
            "FourPhase.Prefix.Numeric.envelope"]
TERMS, CONFIG, STATEMENTS = FILES = ("density.ndjson", "nanoda.json", "statements.txt")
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


def audit(folder, bin_dir, proof, saved, checked_from):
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
    for name in MODULES:
        shutil.copyfile(ROOT/(name+".lean"), folder/(name+".lean"))
    source_hashes = {p.name: digest(p) for p in sorted(folder.glob("*.lean"))}
    if saved:
        shutil.copyfile(ROOT/TERMS, folder/TERMS)
    else:
        for name in IMPORTS+DEPENDENCIES+ORBIT+list(MODULES):
            if name == "CheckSix" and checked_from:
                # Resume the slow table build in a fresh directory. The
                # original inputs and all imports must agree byte for byte.
                # The full export is always checked again in both kernels.
                for key, value in source_hashes.items():
                    if key != "DecimalMaximum.lean":
                        check(digest(checked_from/key) == value, "different input: "+key)
                shutil.copyfile(checked_from/"CheckSix.olean", folder/"CheckSix.olean")
                print("Resuming from the compiled CheckSix table", flush=True)
                continue
            print("Compiling", name, flush=True)
            msg = run("lean", "-o", name+".olean", name+".lean")
            check("warning:" not in msg and "sorryAx" not in msg, msg)
            if name in MODULES:
                def axiom_line(key):
                    if key.endswith(".checked"):
                        names = AXIOMS[:1]
                    elif key.split(".")[-1] in {"refine", "nineteen", "leading_hits", "envelope"}:
                        names = AXIOMS[::2]
                    else:
                        names = AXIOMS
                    return f"'{key}' depends on axioms: [{', '.join(names)}]"
                expected = [axiom_line(key) for key in MODULES[name]]
                check(msg.splitlines() == expected, msg)
            if name != "CheckSix":  # Replay these large checks with the full export below.
                check(run("leanchecker", "-v", name) == "replaying "+name, name)
        with (folder/TERMS).open("wb") as stream:
            run("leanexport", "DecimalMaximum", "--", *NAMES, out=stream)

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
                artifacts={name: digest(folder/name) for name in FILES})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--proof", type=Path, default=PROOF)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--saved", action="store_true", help="replay saved proof terms")
    group.add_argument("--write", action="store_true", help="recreate exported files after a full build")
    p.add_argument("--work", type=Path, help="keep a fresh build directory for inspection")
    p.add_argument("--checked-from", type=Path,
                   help="reuse CheckSix.olean from an earlier local build with identical inputs")
    args = p.parse_args()
    check(not (args.saved and args.checked_from), "cannot resume in saved mode")
    prefix = Path(subprocess.check_output(
        ["lean", "+"+TOOLCHAIN, "--print-prefix"], text=True).strip())
    if args.work:
        args.work = args.work.resolve()
        args.work.mkdir()
    with (nullcontext(args.work) if args.work else tempfile.TemporaryDirectory()) as tmp:
        folder = Path(tmp)
        result = audit(folder, prefix/"bin", args.proof, args.saved, args.checked_from)
        (folder/REPORT).write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
        for name in (*FILES, REPORT):
            if args.write:
                shutil.copyfile(folder/name, ROOT/name)
            check(digest(folder/name) == digest(ROOT/name), name+" differs")
    print("Verified sharp bounds on decimal visits", "from saved export" if args.saved else "from source")


if __name__ == "__main__":
    main()
