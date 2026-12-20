#!/usr/bin/env python3
"""Build and check the equality schedule certificate with the Lean kernel."""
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
DENSITY = ["DecimalPrefix", "DecimalTree", "DecimalNumeric", "DecimalPacked",
           "DecimalWeights", "DecimalGlue"]
DATA = [f"ExactData{i:02}" for i in range(1,19)]
CELLS = [f"ExactCheck{i:02}" for i in range(1,19)]
BASE = IMPORTS + DEPENDENCIES + ORBIT + DENSITY + ["ExactScan"]
PROOFS = BASE + DATA + ["ExactTable"] + CELLS + ["ExactCheck"]
RECORD = "table-build.json"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def check(ok, message):
    if not ok:
        raise ValueError(message)


def materialize(folder, proof):
    check(digest(proof) == PROOF_SHA, "wrong proof archive")
    with ZipFile(proof) as z:
        for name in IMPORTS:
            path = folder / (name+".lean")
            path.write_bytes(z.read(PROOF.stem+"/formal/"+path.name))
    for source, names in [("decimal",DEPENDENCIES), ("orbit",ORBIT), ("density",DENSITY)]:
        path = ROOT.parent / ("appendix-"+source)
        for name in names:
            shutil.copyfile(path/(name+".lean"), folder/(name+".lean"))
    for name in ["ExactScan", *DATA, "ExactTable", *CELLS, "ExactCheck"]:
        shutil.copyfile(ROOT/(name+".lean"), folder/(name+".lean"))
    return {x+".lean": digest(folder/(x+".lean")) for x in PROOFS}


def build(folder, proof, jobs, bin_dir):
    sources = materialize(folder, proof)
    env = dict(os.environ, LEAN_PATH=str(folder), LEAN_NUM_THREADS="2")
    def compile_module(name):
        print("Compiling", name, flush=True)
        proc = subprocess.run([bin_dir/"lean", "-o", name+".olean", name+".lean"],
                              cwd=folder, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, timeout=64800)
        log = proc.stdout.strip()
        (folder/(name+".log")).write_text(log)
        check(proc.returncode == 0 and "warning:" not in log and "sorryAx" not in log,
              name+": "+log[:1200])
        if name == "ExactCheck":
            check(log == "'FourPhase.Prefix.Exacts.checked' depends on axioms: [propext]", log)
        elif name.startswith("Exact"):
            check(not log, log[:400])
        print("Accepted", name, flush=True)

    for name in BASE:
        compile_module(name)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for names in (DATA, CELLS):
            order = sorted(names, key=lambda x: (folder/(x+".lean")).stat().st_size, reverse=True)
            list(pool.map(compile_module, order))
            compile_module("ExactTable" if names == DATA else "ExactCheck")
    result = dict(sources=sources, modules=PROOFS, toolchain=TOOLCHAIN,
                  kernel_theorem="FourPhase.Prefix.Exacts.checked",
                  verifier_sha256=digest(Path(__file__)), dependencies_archive_sha256=PROOF_SHA)
    (folder/RECORD).write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path, help="new build directory to retain")
    p.add_argument("--proof", type=Path, default=PROOF)
    p.add_argument("--jobs", type=int, default=4)
    args = p.parse_args()
    folder = args.work.resolve()
    folder.mkdir()
    prefix = Path(subprocess.check_output(
        ["lean", "+"+TOOLCHAIN, "--print-prefix"], text=True).strip())
    build(folder, args.proof, args.jobs, prefix/"bin")
    print("Lean kernel accepted all 18 leading sums")


if __name__ == "__main__":
    main()
