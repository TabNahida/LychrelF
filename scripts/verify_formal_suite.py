#!/usr/bin/env python3
"""Check the combined ordinary theorem export and a damaged proof from each module."""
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
REPORT = ROOT/"results/formal_suite.json"
TOOLCHAIN = "leanprover/lean4:v4.35.0"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
MODULES = {
    "CodedLychrel": ["Coded.Ternary.shorter"] + [
        f"Coded.{family}.{key}" for family in ("Ternary", "A", "B")
        for key in ("disjoint", "returns", "every_code", "arbitrarily_large", "seed")
    ] + ["Coded.different_shells"],
    "EndpointGrowth": ["EndpointGrowth."+k for k in
                       ("reset", "finite_walk", "length_growth", "band_example", "all_positive")],
    "DyadicGrowth": ["DyadicGrowth."+k for k in
                     ("reset", "finite_walk", "length_growth", "prior_band", "half_step",
                      "all_positive")],
    "Ordinary": ["Ordinary."+k for k in
                 ("width_eq", "reversal", "orbit_eq", "palindrome", "equivalence", "ternary",
                  "six_a", "six_b", "increasing", "growth")],
    "OrbitCounts": ["OrbitCounts."+k for k in
                    ("count_zero", "count_step", "ternary_count", "six_count",
                     "ternary_exponential", "six_exponential")],
    "RunCertificate": ["RunCertificate."+k for k in
                       ("split_correct", "fixed_correct", "meaning", "traverse", "checked", "prior")],
    "PowerBases": ["PowerBases."+k for k in
                   ("period", "family", "five_family", "five_seed", "entrance",
                    "power_avoidance", "visits", "sampled_width", "exact_width")],
    "PowerAncestors": ["PowerAncestors."+k for k in
                       ("even_ancestors", "ancestors", "safe", "depth", "minimum")],
    "PowerCount": ["PowerCount."+k for k in
                   ("five_length", "six_length", "first_length", "all_unique", "all_mem",
                    "all_length", "even_count", "exact_count")],
    "EvenEntrance": ["EvenEntrance."+k for k in
                     ("witness", "only_mirror", "no_mirror_iff", "all_safe_iff", "survival",
                      "decimal_first", "decimal")],
    "EntranceTensor": ["EntranceTensor."+k for k in
                       ("membership", "paired_factor", "paired_minor", "level_count",
                        "natural_cut", "half_block", "full_axis", "independent")],
    "Mersenne": ["Mersenne."+k for k in
                 ("covers", "chain_hit", "short_times", "short_iff", "least",
                  "existence", "early", "sizes", "exact_count")],
    "SixDigits": ["SixDigits."+k for k in
                  ("backward", "forward", "odd_rows", "even_rows", "membership", "signal",
                   "tag_bound", "paired_factor", "paired_minor", "natural_cut", "full_axis",
                   "independent")],
    "PositiveSteps": ["VanLandingham."+k for k in
                      ("strict_iff", "of_strict", "next_iff", "survival_iff",
                       "odd_obstruction", "all_iff", "first_after", "decimal_first")],
    "Repdigits": ["Repdigits."+k for k in
                  ("drain", "merge", "long", "binary", "single_digit", "two_digits",
                   "three_digits", "classification", "not_strict")],
    "FirstMinimum": ["VanLandingham."+k for k in
                     ("sharp", "binary_minimum", "quaternary", "quaternary_minimum",
                      "strict_quaternary_bounds")],
    "SixSteps": ["SixSteps."+k for k in
                 ("continue_iff", "quiet_of_first", "decision", "clear_iff", "survival", "two_steps")],
    "ShortSteps": ["ShortSteps."+k for k in
                   ("three_low", "three_high", "four_low", "four_mid", "four_high",
                    "one_step", "survival")],
    "FiveDelay": ["FiveDelay."+k for k in
                  ("stretch", "exit_chain", "timing", "two_hits", "all_times", "unbounded")],
    "EntranceBound": ["EntranceBound."+k for k in
                      ("grow", "six_by", "horizon", "first_bound", "survival", "lower_family")],
    "FiveChains": ["FiveChains."+k for k in
                   ("up", "stay", "all_odd", "no_fork", "parent_unique")],
    "FiveCode": ["FiveCode."+k for k in
                 ("recover", "balanced_carries", "double", "realize", "law", "predecessor")],
    "FiveDepth": ["FiveDepth."+k for k in
                  ("no_gap", "half", "iterate_iff", "depth_iff")],
    "FiveRoots": ["FiveRoots."+k for k in
                  ("backward", "forward", "root_valid", "arrives", "membership", "layer_nonempty",
                   "interval", "unique_scale", "complete")],
}
WITHOUT_CHOICE = {"Ordinary.width_eq", "OrbitCounts.count_zero", "OrbitCounts.count_step",
                  "PowerCount.five_length", "EntranceTensor.paired_factor",
                  "EntranceTensor.half_block", "SixDigits.tag_bound", "VanLandingham.sharp"}
TARGETS = sum(MODULES.values(), [])
FILES = ("ordinary.ndjson", "nanoda.json", "statements.txt")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def axiom_log(keys):
    def permitted(k):
        if k == "PowerCount.five_length":
            return ["propext"]
        return [a for a in AXIOMS if a != "Classical.choice" or k not in WITHOUT_CHOICE]
    return [f"'{k}' does not depend on any axioms" if k == "EntranceTensor.paired_factor" else
            f"'{k}' depends on axioms: [{', '.join(permitted(k))}]" for k in keys]


def inspect_terms(path):
    """Resolve declarations and retain byte offsets for one negative control per module."""
    names, found, axioms, sort = {0: ""}, {}, [], None
    with path.open("rb") as stream:
        header = json.loads(stream.readline())["meta"]
        while True:
            offset = stream.tell()
            raw = stream.readline()
            if not raw:
                break
            line = json.loads(raw)
            if "in" in line:
                node = line.get("str") or line["num"]
                parent = names[node["pre"]]
                name = str(node.get("str", node.get("i")))
                names[line["in"]] = parent+"."+name if parent else name
            if "sort" in line and sort is None:
                sort = line["ie"]
            if "axiom" in line:
                axioms.append(names[line["axiom"]["name"]])
            if "thm" in line:
                thm = line["thm"]
                name = names[thm["name"]]
                if name in TARGETS:
                    require(name not in found and sort not in (None, thm["value"]), name)
                    thm["value"] = sort
                    damaged = (json.dumps(line, separators=(",", ":"))+"\n").encode()
                    found[name] = (offset, len(raw), damaged)
    require(sorted(axioms) == sorted(AXIOMS), "export axiom list")
    require(sorted(found) == sorted(TARGETS), "export target list")
    return header, found


def config():
    return dict(export_file_path=FILES[0], permitted_axioms=AXIOMS,
                unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                print_success_message=True, pp_declars=TARGETS, pp_output_path=FILES[2],
                pp_options=dict(proofs=False, width=100))


def check(folder, saved=None):
    toolchain = Path(subprocess.check_output(
        ["lean", "+"+TOOLCHAIN, "--print-prefix"], text=True).strip())/"bin"
    env = dict(os.environ, LEAN_PATH=str(folder), LEAN_NUM_THREADS="2")

    def run(name, *args, output=None, reject=None):
        result = subprocess.run([toolchain/name, *args], cwd=folder, env=env, text=True,
                                stdout=output or subprocess.PIPE, stderr=subprocess.PIPE, timeout=600)
        msg = ((result.stdout or "")+result.stderr).strip()
        if reject is None:
            require(result.returncode == 0, name+" failed\n"+msg[:1500])
        else:
            require(result.returncode > 0 and reject in msg, name+" control failed\n"+msg[:1500])
        return msg

    sources = {}
    for name, keys in MODULES.items():
        path = folder/(name+".lean")
        shutil.copyfile(ROOT/"formal"/path.name, path)
        sources[path.name] = digest(path)
        if saved is None:
            log = run("lean", "-o", name+".olean", path.name)
            require(log.splitlines() == axiom_log(keys), log)
            require(run("leanchecker", "-v", name) == "replaying "+name, "module replay")
    export, setup, statements = (folder/p for p in FILES)
    if saved is None:
        with export.open("wb") as stream:
            run("leanexport", "OrbitCounts", "FiveRoots", "FirstMinimum", "--", *TARGETS,
                output=stream)
    else:
        shutil.copyfile(saved/export.name, export)
    setup.write_text(json.dumps(config(), indent=2)+"\n")
    header, edits = inspect_terms(export)
    require("Lean default kernel accepts the solution" in run("leanchecker", "--from-export", export),
            "kernel replay")
    statements.touch()
    msg = run("nanoda_bin", setup)
    m = re.fullmatch(r"Checked (\d+) declarations with no errors", msg)
    require(m, msg)
    require(re.findall(r"^theorem ([\w.]+)", statements.read_text(), re.M) == TARGETS, "signatures")
    if saved is not None:
        for path in (setup, statements):
            require((saved/path.name).read_bytes() == path.read_bytes(), path.name)

    options = config()
    options.pop("pp_output_path")
    options.pop("pp_declars")
    control = folder/"negative.json"
    control.write_text(json.dumps(dict(options, permitted_axioms=AXIOMS[:2])))
    run("nanoda_bin", control, reject='unpermitted axiom "Quot.sound"')
    bad = folder/"incorrect.ndjson"
    control.write_text(json.dumps(dict(options, export_file_path=bad.name)))
    terms = export.read_bytes()
    controls = [keys[-1] for keys in MODULES.values()]
    for name in controls:
        pos, width, replacement = edits[name]
        bad.write_bytes(terms[:pos]+replacement+terms[pos+width:])
        run("leanchecker", "--from-export", bad, reject=f"declaration type mismatch, '{name}'")
        run("nanoda_bin", control, reject="assertion failed: self.def_eq")
    return dict(toolchain=TOOLCHAIN, nanoda=run("nanoda_bin", "--help").splitlines()[0],
                sources=sources, checker_sha256=digest(Path(__file__)), export=header,
                artifacts={name: digest(folder/name) for name in FILES}, modules=MODULES,
                axioms=AXIOMS, targets_without_choice=sorted(WITHOUT_CHOICE), targets=len(TARGETS),
                declarations_checked=int(m[1]), accepted_by=["leanchecker", "nanoda_bin"],
                damaged_proofs_rejected_by_both=controls, missing_permission_rejected_by=["nanoda_bin"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--saved", type=Path, help="recheck a saved export without compilation")
    parser.add_argument("--keep", type=Path, help="keep the checked export and signatures")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        data = check(folder, args.saved)
        text = json.dumps(data, sort_keys=True, indent=2)+"\n"
        if args.write:
            REPORT.write_text(text)
        require(REPORT.read_text() == text, "different formal replay")
        if args.keep:
            args.keep.mkdir(parents=True, exist_ok=True)
            for path in FILES:
                shutil.copyfile(folder/path, args.keep/path)
    print("Verified", data["targets"], "theorems and", data["declarations_checked"],
          "declarations with two kernels and all negative controls")


if __name__ == "__main__":
    main()
