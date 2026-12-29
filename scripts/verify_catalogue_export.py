#!/usr/bin/env python3
"""Verify the Lean certificates for the selected ordinary seed in every catalogue base."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT/"results/ordinary_catalog.json"
REPORT = ROOT/"results/catalogue_lean.json"
MODULES = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
           "RunCertificate", "HexLiteral")
TOOLCHAIN = "leanprover/lean4:v4.35.0"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
SHARED = ["RunCertificate."+s for s in
          ("split_correct", "fixed_correct", "meaning", "traverse", "checked", "prior")]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def target(b):
    return "Catalogue.base"+str(b)


class Kernels:
    def __init__(self, folder):
        self.folder = folder.resolve()
        self.env = dict(os.environ, LEAN_PATH=str(self.folder), LEAN_NUM_THREADS="2")
        self.tools = Path(subprocess.check_output(
            ["lean", "+"+TOOLCHAIN, "--print-prefix"], text=True).strip())/"bin"

    def run(self, prog, *args, out=None, reject=None):
        task = subprocess.run([self.tools/prog, *args], cwd=self.folder, env=self.env,
                              stdout=out or subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True, timeout=int(os.environ.get("LYCHRELF_LEAN_TIMEOUT", 10800)))
        msg = ((task.stdout or "")+task.stderr).strip()
        ok = task.returncode == 0 if reject is None else task.returncode > 0 and reject in msg
        require(ok, f"{prog} {args[:2]} returned {task.returncode}\n{msg[:1200]}")
        return msg

    def compile(self, name, keys=None):
        msg = self.run("lean", "-o", name+".olean", name+".lean")
        if keys is not None:
            require(msg.splitlines() == [
                f"'{k}' depends on axioms: [{', '.join(AXIOMS)}]" for k in keys
            ], name+" axiom report\n"+msg[:1200])
        require(self.run("leanchecker", "-v", name) == "replaying "+name, "module replay "+name)

    def common(self):
        for name in MODULES:
            path = self.folder/(name+".lean")
            shutil.copyfile(ROOT/"formal"/path.name, path)
            self.compile(name, SHARED if name == "RunCertificate" else None)

    def export(self, name, bases):
        keys = list(map(target, bases))
        self.compile(name, keys)
        with (self.folder/(name+".ndjson")).open("wb") as out:
            self.run("leanexport", name, "--", *SHARED, *keys, out=out)
        print("Compiled and exported", name, len(keys), "theorems", flush=True)


def integer(digits):
    """Parse a canonical decimal literal without changing Python's global conversion limit."""
    require(isinstance(digits, str) and re.fullmatch(r"0|[1-9][0-9]*", digits), "not a literal")

    def parse(s):
        if len(s) <= 500:
            return int(s)
        k = len(s)//2
        return parse(s[:-k])*10**k+parse(s[-k:])
    return parse(digits)


def fingerprint(base, number, length):
    """Recover the canonical base-b input directly from the exported natural number."""
    require(base >= 2 and length > 0 and base**(length-1) <= number < base**length, "seed width")
    digits = []

    def unpack(n, width):
        if width <= 64:
            segment = []
            for _ in range(width):
                n, d = divmod(n, base)
                segment.append(str(d))
            digits.extend(reversed(segment))
            return
        k = width//2
        x, y = divmod(n, base**k)
        unpack(x, width-k)
        unpack(y, k)
    unpack(number, length)
    return sha256(",".join(digits).encode()).hexdigest()


def inspect_terms(path, records):
    """Read the exported application tree independently of the witness writer."""
    names, expressions, axioms = {0: ""}, {}, []
    shared, found = set(), set()
    goal = {target(r["base"]): r for r in records}
    control = min(records, key=lambda r: r["length"])
    damage = sort = None

    def app(i):
        pair = expressions[i]
        require(isinstance(pair, tuple) and len(pair) == 2, "expected application")
        return pair

    def number(i):
        if isinstance(expressions[i], str) and expressions[i].isdigit():
            return integer(expressions[i])
        f, inst = app(i)
        g, val = app(f)
        head, ty = app(g)
        inst_head, copy = app(inst)
        require(expressions[head] == "OfNat.ofNat" and expressions[ty] == "Nat" and
                expressions[inst_head] == "instOfNatNat" and val == copy, "natural numeral")
        return integer(expressions[val])

    def read_statement(i, wanted):
        f, seed = app(i)
        g, _proof = app(f)
        symbol, base = app(g)
        require(expressions[symbol] == "Coded.Lychrel", "wrong theorem predicate")
        b = number(base)
        require(b == wanted["base"], "wrong base")
        require(fingerprint(b, number(seed), wanted["length"]) == wanted["seed_sha256"],
                f"wrong seed in base {b}")

    with path.open("rb") as stream:
        header = json.loads(stream.readline())["meta"]
        while True:
            pos = stream.tell()
            raw = stream.readline()
            if not raw:
                break
            line = json.loads(raw)
            if "in" in line:
                tag = line.get("str") or line["num"]
                parent = names[tag["pre"]]
                name = str(tag.get("str", tag.get("i")))
                names[line["in"]] = parent+"."+name if parent else name
            if "app" in line:
                node = line["app"]
                expressions[line["ie"]] = (node["fn"], node["arg"])
            if "const" in line:
                expressions[line["ie"]] = names[line["const"]["name"]]
            if "natVal" in line:
                expressions[line["ie"]] = line["natVal"]
            if "sort" in line and sort is None:
                sort = line["ie"]
            if "axiom" in line:
                axioms.append(names[line["axiom"]["name"]])
            if "thm" not in line:
                continue
            thm = line["thm"]
            name = names[thm["name"]]
            if name in SHARED:
                shared.add(name)
            if re.fullmatch(r"Catalogue\.base[0-9]+", name):
                require(name in goal and name not in found, "unexpected or repeated theorem "+name)
                require(not thm["levelParams"], "unexpected universe parameters")
                read_statement(thm["type"], goal[name])
                found.add(name)
                if name == target(control["base"]):
                    require(sort is not None and thm["value"] != sort, "bad witness control")
                    thm["value"] = sort
                    damage = (name, pos, len(raw), (json.dumps(line)+"\n").encode())
    require(damage and found == set(goal) and shared == set(SHARED), "missing theorem")
    require(sorted(axioms) == sorted(AXIOMS), "export axiom set")
    require(not any(x.startswith("HexLiteral.") for x in names.values()), "parser in proof")
    return header, damage


def replay(kernels, name, records, *, controls=True):
    folder = kernels.folder
    proof = folder/(name+".ndjson")
    header, edit = inspect_terms(proof, records)
    options = dict(export_file_path=proof.name, permitted_axioms=AXIOMS,
                   unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                   print_success_message=True, pp_declars=SHARED, pp_output_path=name+".txt",
                   pp_options=dict(proofs=False, width=94))
    config = folder/(name+".json")
    config.write_text(json.dumps(options, indent=2)+"\n")
    statements = folder/(name+".txt")
    statements.write_text("")
    msg = kernels.run("nanoda_bin", config)
    ok = re.fullmatch(r"Checked (\d+) declarations with no errors", msg)
    require(ok, msg[:1000])
    require(re.findall(r"^theorem ([\w.]+)", statements.read_text(), re.M) == SHARED,
            "unreadable checker interface")
    msg = kernels.run("leanchecker", "--from-export", proof)
    require("Lean default kernel accepts the solution" in msg, msg)
    row = dict(bases=[r["base"] for r in records], declarations_checked=int(ok[1]),
               source_sha256=digest(folder/(name+".lean")), export_sha256=digest(proof),
               export=header, kernel_replay=["leanchecker", "nanoda_bin"])
    if controls:
        bad, pos, width, replacement = edit
        damaged = folder/(name+".damaged.ndjson")
        terms = proof.read_bytes()
        damaged.write_bytes(terms[:pos]+replacement+terms[pos+width:])
        try:
            options.pop("pp_output_path")
            options.pop("pp_declars")
            cfg = folder/(name+".negative.json")
            cfg.write_text(json.dumps(dict(options, export_file_path=damaged.name)))
            kernels.run("nanoda_bin", cfg, reject="assertion failed: self.def_eq")
            kernels.run("leanchecker", "--from-export", damaged,
                        reject=f"declaration type mismatch, '{bad}'")
        finally:
            damaged.unlink(missing_ok=True)
        row["wrong_proof_rejected_by_both"] = bad
    print("Checked", name, len(records), "explicit seed statements and both kernels", flush=True)
    return row


def inputs():
    paths = [ROOT/"formal"/(name+".lean") for name in MODULES]+[INDEX, Path(__file__).resolve()]
    return {str(p.relative_to(ROOT)): digest(p) for p in paths}


def cases():
    data = json.loads(INDEX.read_bytes())
    records = {r["base"]: r for r in data["entries"]}
    require(len(records) == len(data["entries"]) == data["total"] == 209 and
            sum(b % 2 for b in records) == data["odd"] == 72, "catalogue coverage")
    return records


def verify(work, saved, rebuild, keep, workers):
    kernels = Kernels(work)
    records, initial = cases(), inputs()
    archive = saved or rebuild
    if archive is None:
        sys.path.insert(0, str(ROOT))
        from scripts.catalogue_terms import generate
        groups = generate(work)
    else:
        old = json.loads(REPORT.read_bytes())
        require(old["inputs"] == initial, "source or catalogue changed")
        groups = {k: r["bases"] for k, r in old["batches"].items()}
        for name, row in old["batches"].items():
            require(re.fullmatch("Seeds[0-9]{2}", name), "batch name")
            files = {".lean": "source_sha256"}
            if saved:
                files[".ndjson"] = "export_sha256"
            for ext, field in files.items():
                path = work/(name+ext)
                shutil.copyfile(archive/path.name, path)
                require(digest(path) == row[field], "changed batch "+path.name)
    require(sorted(sum(groups.values(), [])) == sorted(records), "incomplete or overlapping batches")
    if saved is None:
        kernels.common()

    def batch(name):
        bases = groups[name]
        if saved is None:
            kernels.export(name, bases)
        row = replay(kernels, name, [records[b] for b in bases])
        if keep:
            for ext in (".lean", ".ndjson"):
                shutil.copyfile(work/(name+ext), keep/(name+ext))
        return row

    if keep:
        keep.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        batches = dict(zip(groups, pool.map(batch, groups)))
    require(inputs() == initial, "changed verification inputs")
    return dict(coverage="One selected seed per base in ordinary_catalog.json, including time zero.",
                toolchain=TOOLCHAIN, nanoda=kernels.run("nanoda_bin", "--help").splitlines()[0],
                inputs=initial, checker_targets=SHARED, axioms=AXIOMS,
                theorem_predicate="Coded.Lychrel", base_count=len(records),
                odd_base_count=sum(b % 2 for b in records), batches=batches,
                seed_digits=sum(r["length"] for r in records.values()),
                longest_seed=max(records, key=lambda b: records[b]["length"]),
                limits=["No claim of minimality or priority.", "No result for decimal 196."])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--saved", type=Path, help="run both kernels on previously exported terms")
    mode.add_argument("--rebuild", type=Path, help="compile previously generated Lean sources")
    parser.add_argument("--keep", type=Path, help="keep generated sources and exports")
    parser.add_argument("--workers", type=int, default=1, help="simultaneous batches")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("at least one worker is required")
    if args.keep and (args.saved or args.rebuild):
        parser.error("--keep is for newly generated proofs")
    with TemporaryDirectory() as folder:
        result = verify(Path(folder), args.saved, args.rebuild, args.keep, args.workers)
    text = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        REPORT.write_text(text)
    require(text == REPORT.read_text(), "saved catalogue proof report differs")
    print("Verified", result["base_count"], "natural-number theorems with both kernels,",
          result["odd_base_count"], "odd bases")


if __name__ == "__main__":
    main()
