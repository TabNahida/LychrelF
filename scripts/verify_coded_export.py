#!/usr/bin/env python3
"""Recompile the proof, then check its dependency closure in Lean and Nanoda.

Uses the checkers shipped with the pinned Lean toolchain. The two negative
controls are derived only in the temporary directory. Never edits the proof.
"""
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
REPORT = ROOT / "results/coded_export.json"
PROOF = ROOT / "formal/CodedLychrel.lean"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
TARGETS = (["Coded.Ternary.shorter"] +
           [f"Coded.{family}.{name}" for family in ("Ternary", "A", "B")
            for name in ("disjoint", "returns", "every_code", "arbitrarily_large", "seed")] +
           ["Coded.different_shells"])


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def inspect_export(path, corrupted):
    """Locate the named constants and replace exactly the last target's proof."""
    names, axioms, found = {0: ""}, [], []
    replacement = None
    changed = False
    with path.open("rb") as original, corrupted.open("wb") as bad:
        meta = original.readline()
        bad.write(meta)
        header = json.loads(meta)["meta"]
        for raw in original:
            row = json.loads(raw)
            if "in" in row:
                node = row.get("str") or row["num"]
                prefix = names[node["pre"]]
                last = str(node["str"] if "str" in node else node["i"])
                names[row["in"]] = prefix + "." + last if prefix else last
            if "axiom" in row:
                axioms.append(names[row["axiom"]["name"]])
            if "sort" in row and replacement is None:
                replacement = row["ie"]
            if "thm" in row:
                thm = row["thm"]
                name = names[thm["name"]]
                if name in TARGETS:
                    found.append(name)
                if name == TARGETS[-1]:
                    require(replacement is not None and thm["value"] != replacement, "no sort")
                    thm["value"] = replacement
                    raw = (json.dumps(row, separators=(",", ":")) + "\n").encode()
                    changed = True
            bad.write(raw)
    require(sorted(axioms) == sorted(AXIOMS), "export axiom list")
    require(changed and sorted(found) == sorted(TARGETS), "export target list")
    return header


def check(work):
    toolchain = Path(subprocess.check_output(
        ["lean", "+" + TOOLCHAIN, "--print-prefix"], text=True).strip()) / "bin"
    env = dict(os.environ, LEAN_PATH=str(work), LEAN_NUM_THREADS="2")

    def run(*args, output=None, reject=None):
        result = subprocess.run([toolchain / args[0], *args[1:]], cwd=work, env=env, text=True,
                                stdout=output or subprocess.PIPE, stderr=subprocess.PIPE, timeout=600)
        log = (result.stdout or "") + result.stderr
        if reject:
            require(result.returncode > 0 and reject in log, "unexpected negative control\n" + log[:800])
        else:
            require(result.returncode == 0, log[:1200])
        return log.strip()

    source = work / PROOF.name
    shutil.copyfile(PROOF, source)
    compiled = run("lean", "-o", "CodedLychrel.olean", source.name)
    require(compiled.splitlines() == [
        f"'{name}' depends on axioms: [{', '.join(AXIOMS)}]" for name in TARGETS
    ], "unexpected axiom report")
    require(run("leanchecker", "-v", "CodedLychrel") == "replaying CodedLychrel", "module replay")
    export = work / "coded.ndjson"
    with export.open("wb") as out:
        run("leanexport", "CodedLychrel", "--", *TARGETS, output=out)
    broken = work / "wrong.ndjson"
    header = inspect_export(export, broken)
    ok = run("leanchecker", "--from-export", export)
    require("Lean default kernel accepts the solution" in ok, ok)
    statements = work / "statements.txt"
    statements.touch()
    config = {"export_file_path": export.name, "permitted_axioms": AXIOMS,
              "unpermitted_axiom_hard_error": True, "nat_extension": True, "string_extension": True,
              "pp_declars": TARGETS, "pp_output_path": statements.name, "print_success_message": True,
              "pp_options": {"proofs": False, "width": 92}}
    setup = work / "nanoda.json"
    setup.write_text(json.dumps(config, indent=2) + "\n")
    message = run("nanoda_bin", setup)
    count = re.fullmatch(r"Checked (\d+) declarations with no errors", message)
    require(count, message)
    actual = re.findall(r"^theorem ([\w.]+)", statements.read_text(), re.M)
    require(actual == TARGETS, "missing theorem signatures")
    negative = work / "negative.json"
    negative.write_text(json.dumps(dict(config, permitted_axioms=AXIOMS[:2])))
    run("nanoda_bin", negative, reject='unpermitted axiom "Quot.sound"')
    negative.write_text(json.dumps(dict(config, export_file_path=broken.name)))
    run("nanoda_bin", negative, reject="assertion failed: self.def_eq")
    run("leanchecker", "--from-export", broken,
        reject="declaration type mismatch, 'Coded.different_shells'")
    require(re.findall(r"^theorem ([\w.]+)", statements.read_text(), re.M) == TARGETS, "signatures")
    version = run("nanoda_bin", "--help").splitlines()[0]
    return {"lean_sha256": digest(source), "toolchain": TOOLCHAIN, "export": header,
            "export_sha256": digest(export), "declarations_checked": int(count[1]),
            "targets": TARGETS, "axioms": AXIOMS, "module_replay": "passed",
            "lean_export_replay": "passed", "nanoda": version, "nanoda_export_replay": "passed",
            "wrong_proof_rejected_by": ["leanchecker", "nanoda_bin"],
            "missing_Quot.sound_permission_rejected_by": ["nanoda_bin"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--keep", type=Path, help="also keep proof export and Nanoda input here")
    args = parser.parse_args()
    with TemporaryDirectory() as work:
        report = check(Path(work))
        text = json.dumps(report, indent=2) + "\n"
        if args.write:
            REPORT.write_text(text)
        require(text == REPORT.read_text(), "export report differs")
        if args.keep:
            args.keep.mkdir(parents=True, exist_ok=True)
            for name in ("coded.ndjson", "statements.txt", "nanoda.json"):
                shutil.copyfile(Path(work) / name, args.keep / name)
    print(f"Lean and Nanoda checked {len(TARGETS)} targets, "
          f"{report['declarations_checked']} declarations and both negative controls")


if __name__ == "__main__":
    main()
