#!/usr/bin/env python3
"""Make reproducible local proof and source archives without network operations."""
import argparse
from hashlib import sha256
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/"build/release"
REFERENCE = "45c0a7e1795537237495476398fbc65dc23498c8"
BASE = "https://github.com/TabNahida/LychrelF/blob/"+REFERENCE+"/docs/"
GROWTH = ("LICENSE", "docs/two-pair-growth.md", "docs/growth-means.md",
          "formal/CodedLychrel.lean", "formal/EndpointGrowth.lean",
          "scripts/native.py", "scripts/growth_means.cpp", "scripts/verify_growth_export.py",
          "scripts/verify_growth_means.py", "results/growth_means.json", "results/growth_export.json")
NAME = "LychrelF-growth"
# The replay directory may be nested under the original checkout's build/.
# Pin each command to the extracted xmake.lua, even when a parent has .xmake/.
NATIVE_BUILD = (("xmake", "f", "-P", ".", "-m", "release"),
                ("xmake", "-P", ".", "-j4"),
                ("xmake", "test", "-P", "."))
CONTROLS = ("power_ancestors", "entrance_tensor", "short_ancestors", "entrance_times",
            "six_cuts", "five_chains", "inverse_interval", "positive_steps")
AI = ("OpenAI Codex assisted with the mathematics, development, formalization, verification and "
      "documentation. These materials make no assertion of priority, personal review or peer review.")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def hashed(data):
    return sha256(data).hexdigest()


def member(path):
    key = PurePosixPath(path)
    check(bool(key.parts) and not key.is_absolute() and ".." not in key.parts
          and key.as_posix() == path and "\\" not in path and "\n" not in path
          and "\r" not in path, "unsafe archive path")
    return key


def growth_text():
    return f"""# Growth of ordinary reverse-and-add

For each positive integer r put N = 2^r. In every integer base strictly
above 8N^3 - 4N^2 and at most 8N^3 - 3N^2, the asymptotic lower rate
of digit growth from every positive integer is at least 1/(2r+3).
The [proof](docs/two-pair-growth.md) uses two outer pairs. The
[companion computation](docs/growth-means.md) gives separate bounds
in small bases. Continue addition through any palindrome. Growth alone
does not decide whether a palindrome is ever reached.

## Replay from this directory

~~~sh
sha256sum -c SHA256SUMS
python3 -B scripts/verify_growth_export.py
python3 -B scripts/verify_growth_means.py
~~~

The first Python command uses elan and the installed leanprover/lean4:v4.35.0
release including leanchecker, leanexport and nanoda_bin. No Mathlib is used.
It builds both source modules in isolation, checks the five theorems and
two negative controls, and compares the report. The last command needs
Python 3.10 or later and g++ with C++20. It reconstructs and audits the ten
finite graphs without the Lean toolchain.

## Replay of the included proof terms without recompiling

~~~sh
cd export
bin="$(lean +leanprover/lean4:v4.35.0 --print-prefix)/bin"
"$bin/leanchecker" --from-export growth.ndjson
"$bin/nanoda_bin" nanoda.json
~~~

Nanoda writes the theorem signatures to statements.txt. The proof terms
have no dependency on the C++ programs. The source-level replay above
also checks their connection to the Lean files.

This is a local supplement with no publication identifier. The file
formal/CodedLychrel.lean is the unchanged arithmetic dependency from
revision {REFERENCE}. Earlier background links in the
two notes refer to that public revision. The new results are separate
local files. See LICENSE for the repository license text.

{AI}
""".encode()


def growth_files(export):
    files = {name: (ROOT/name).read_bytes() for name in GROWTH}
    for name in ("growth.ndjson", "statements.txt", "nanoda.json"):
        files["export/"+name] = (export/name).read_bytes()
    report = json.loads(files["results/growth_export.json"])
    check(hashed(files["export/growth.ndjson"]) == report["export_sha256"], "export hash")
    for key, value in report["sources"].items():
        check(hashed(files["formal/"+key]) == value, key)
    for key, value in json.loads(files["results/growth_means.json"])["sources"].items():
        check(hashed(files["scripts/"+key]) == value, key)
    setup = json.loads(files["export/nanoda.json"])
    check(setup["export_file_path"] == "growth.ndjson" and setup["pp_output_path"] == "statements.txt"
          and setup["pp_declars"] == report["targets"] and setup["permitted_axioms"] == report["axioms"]
          and setup["unpermitted_axiom_hard_error"] is True, "checker configuration")
    for key in ("docs/two-pair-growth.md", "docs/growth-means.md"):
        note = files[key].decode()
        for title in ("universal-exterior-growth.md", "periodic-local-obstructions.md",
                      "binary-three-cluster-normal-form.md"):
            note = note.replace("]("+title+")", "]("+BASE+title+")")
        files[key] = note.encode()
    files["README.md"] = growth_text()
    return files


def formal_files(export):
    script = "scripts/verify_formal_suite.py"
    record = "results/formal_suite.json"
    files = {name: (ROOT/name).read_bytes() for name in
             ("LICENSE", script, record, "docs/formal-suite.md", "docs/dyadic-growth.md",
              "docs/two-pair-growth.md", "docs/power-entrance.md", "docs/power-of-two-family.md",
              "docs/even-entrance.md", "docs/entrance-tensor.md", "docs/power-of-two-preimages.md",
              "docs/universal-exterior-growth.md", "docs/positive-steps.md", "docs/entrance-times.md",
              "docs/mersenne-ancestors.md", "docs/six-ancestors.md", "docs/six-cuts.md",
              "docs/five-chains.md", "docs/ancestor-counts.md", "tests/test_five_chains.py")}
    report = json.loads(files[record])
    check(hashed(files[script]) == report["checker_sha256"], "checker hash")
    check(report["targets"] == 179 and len(report["modules"]) == 24
          and report["declarations_checked"] == 6915, "combined theorem set")
    for result in CONTROLS:
        path = "results/"+result+".json"
        files[path] = (ROOT/path).read_bytes()
        control = json.loads(files[path])
        if result == "positive_steps":
            inputs = control["inputs"]
        else:
            inputs = {"scripts/"+name: value for name, value in control["sources"].items()}
        check("scripts/verify_"+result+".py" in inputs, "missing control driver")
        for name, digest in inputs.items():
            p = member(name)
            check(len(p.parts) == 2 and p.parts[0] in ("scripts", "lychrelf")
                  and p.suffix in (".py", ".cpp") and (ROOT/name).resolve() == ROOT/name, name)
            raw = (ROOT/name).read_bytes()
            check(hashed(raw) == digest and files.get(name, raw) == raw, name)
            files[name] = raw
    for prefix, base, key in (("formal", ROOT/"formal", "sources"),
                              ("export", export, "artifacts")):
        for name, digest in report[key].items():
            check(member(name).name == name, "invalid local file")
            raw = (base/name).read_bytes()
            check(hashed(raw) == digest, name)
            files[prefix+"/"+name] = raw
    note = files["docs/two-pair-growth.md"].decode()
    note = note.replace("[companion study](growth-means.md)", "companion study")
    note = note.split("## 5. Checking the proof")[0]+"## 5. Checking the proof\n\n"
    note += "Use the [combined export](formal-suite.md) included here.\n"
    files["docs/two-pair-growth.md"] = note.encode()
    files["docs/six-cuts.md"] = files["docs/six-cuts.md"].replace(
        b"[orbit codes](orbit-tensor.md)", b"orbit codes in the research snapshot")
    for name in ("docs/power-of-two-family.md", "docs/universal-exterior-growth.md",
                 "docs/power-of-two-preimages.md"):
        def background(match):
            ref = match[1]
            if "://" in ref or ref.startswith("#") or "docs/"+ref.split("#")[0] in files:
                return match[0]
            target = BASE.removesuffix("docs/")+ref[3:] if ref.startswith("../") else BASE+ref
            return "]("+target+")"

        files[name] = re.sub(r"\]\(([^)\s]+)\)", background, files[name].decode()).encode()
    files["README.md"] = f"""# Ordinary reverse-and-add in Lean

The [theorem guide](docs/formal-suite.md) explains the arithmetic
interface, explicit Lychrel numbers, disjoint trajectory counts and
[digit growth](docs/dyadic-growth.md). A [five-digit construction](docs/power-entrance.md)
works in all power-of-two bases and gives an exact count of all
ancestors of a specified target. The [extension](docs/even-entrance.md)
characterizes power-of-two bases by their palindromic ancestors.
The [complete classification](docs/five-chains.md) handles every
integer base. See the [two time conventions](docs/positive-steps.md)
for the different base-four minima and the [incoming path analysis](docs/entrance-times.md)
for first positive hits. The [five-digit](docs/entrance-tensor.md)
and [six-digit](docs/six-cuts.md) tensor analyses include further
mathematics outside the formal proofs. Start with formal/Ordinary.lean
for the arithmetic and formal/FiveRoots.lean for the full inverse set.
The 179 target theorems share one closure of 6,915 declarations.

## Verify from this directory

~~~sh
sha256sum -c SHA256SUMS
python3 -B scripts/verify_formal_suite.py --saved export
python3 -B scripts/verify_formal_suite.py
~~~

The first Python command uses the included proof terms. The second
rebuilds them from the 24 modules. Both require an installed
leanprover/lean4:v4.35.0 toolchain with elan and its checkers.
For direct kernel checks in a copy of the export directory use

~~~sh
bin="$(lean +leanprover/lean4:v4.35.0 --print-prefix)/bin"
"$bin/leanchecker" --from-export ordinary.ndjson
"$bin/nanoda_bin" nanoda.json
~~~

See export/statements.txt for the signatures rendered by Nanoda.
The following independent controls require Python 3.10 or later,
g++ with C++20 and OpenMP, and the GMP C++ development libraries.

~~~sh
for name in {" ".join(CONTROLS)}
do
  python3 -I -B "scripts/verify_$name.py" || exit 1
done
~~~

Background links and the two-pair replay section are adapted for this
standalone package. CodedLychrel.lean comes from revision
{REFERENCE}. The other 23 modules and the combined
export are later local additions. No publication identifier is claimed.
See LICENSE for the repository license text.

{AI}
""".encode()
    return files


def proof_files(folder):
    """Use only verified exports, sources and digits from the named staging directory."""
    sys.path.insert(0, str(ROOT))
    from scripts.catalogue_digits import verify

    files = formal_files(folder/"joint-export")
    report_name = "results/catalogue_lean.json"
    files[report_name] = (ROOT/report_name).read_bytes()
    report = json.loads(files[report_name])
    for name, expected in report["inputs"].items():
        check(member(name).parts[0] in ("formal", "results", "scripts"), name)
        raw = (ROOT/name).read_bytes()
        check(hashed(raw) == expected and files.get(name, raw) == raw, name)
        files[name] = raw
    for name in ("docs/catalogue-lean.md", "scripts/catalogue_digits.py"):
        files[name] = (ROOT/name).read_bytes()
    digits = (folder/"catalogue/starts.tsv").read_bytes()
    seeds = verify(digits)
    files["catalogue/starts.tsv"] = digits
    groups = report["batches"]
    check(sorted(groups) == [f"Seeds{i:02d}" for i in range(12)], "batch inventory")
    bases = [b for row in groups.values() for b in row["bases"]]
    check(sorted(bases) == sorted(seeds) and len(bases) == report["base_count"] == 209
          and sum(map(len, seeds.values())) == report["seed_digits"] == 502329, "catalogue coverage")
    for batch, row in groups.items():
        for extension, key in ((".lean", "source_sha256"), (".ndjson", "export_sha256")):
            name = "catalogue/"+batch+extension
            raw = (folder/name).read_bytes()
            check(hashed(raw) == row[key], name)
            files[name] = raw
    files["README.md"] += b"""
## Additional catalogue proofs

The [catalogue guide](docs/catalogue-lean.md) explains the 209 explicit
examples, including 72 in odd bases. The 12 batches include their own
copies of common dependencies. Treat the declaration counts separately.
The catalogue alone gives no decimal Lychrel number or global minimum.
The separate FirstMinimum module handles bases two and four.

~~~sh
python3 -I -B scripts/catalogue_digits.py catalogue/starts.tsv
python3 -I -B scripts/verify_catalogue_export.py --saved catalogue
python3 -I -B scripts/verify_catalogue_export.py --rebuild catalogue
~~~

Use an installed toolchain and a 64-bit system with several GiB of
free memory. The default is one batch at a time. The related research
snapshot also contains the generator and the original search records.
All local checks are independent of any publication service.
"""
    return files


def content_tag(paths):
    return hashed(json.dumps(paths, sort_keys=True, separators=(",", ":")).encode())[:12]


def source_paths():
    """Bind the current source tree without rewriting the historical research manifest."""
    roots = ("docs", "formal", "lychrelf", "results", "scripts", "tests",
             "README.md", "README.zh-CN.md", "xmake.lua", ".gitignore", "LICENSE", "pyproject.toml")
    names = subprocess.check_output(["git", "ls-tree", "-rz", "--name-only", "HEAD", "--", *roots],
                                    cwd=ROOT, text=True)
    paths = {}
    for name in names.removesuffix("\0").split("\0"):
        path = ROOT/member(name)
        check(path.resolve() == path and path.is_file(), "unexpected source path "+name)
        paths[name] = hashed(path.read_bytes())
    check("xmake.lua" in paths and "README.md" in paths, "incomplete source tree")
    check(subprocess.run(["git", "diff", "--quiet", "HEAD", "--", *roots], cwd=ROOT).returncode == 0,
          "tracked sources differ from HEAD")
    return paths


def source_notes():
    build_commands = "\n".join(" ".join(command) for command in NATIVE_BUILD)
    return f"""# Local research snapshot

This snapshot contains tracked project files listed in SHA256SUMS.
The [research entry point](README.md) ([中文](README.zh-CN.md))
links the theorems, computational scope and limitations. The public
archive identified in [the status note](docs/submission-status.md)
describes only the older revision named there. No publication or
identifier is implied for these files.

~~~sh
sha256sum -c SHA256SUMS
{build_commands}
python3 -B scripts/replay_ordinary.py --bin-dir build/native
python3 -B scripts/replay_ordinary.py --groups lean
python3 -B scripts/replay_ordinary.py --groups catalogue_lean
~~~

The last two commands need the separate Lean toolchain. See the README for
the optional large searches and their resource requirements. Git history,
local drafts, compiler outputs, private configuration and temporary
certificates are outside the snapshot. Scripts that compare to Git blobs
require the original repository. SHA256SUMS checks all extracted content.

{AI}
""".encode()


def build(folder, title, paths, fetch):
    folder.mkdir(parents=True, exist_ok=True)
    check(member(title).name == title and "SHA256SUMS" not in paths, "reserved name")
    with TemporaryDirectory(dir=folder) as staging:
        archive, checksum, digest = assemble(Path(staging), title, paths, fetch)
        final = folder/archive.name
        archive.replace(final)
        checksum.replace(folder/checksum.name)
    print(final, len(paths)+1, "members", digest, flush=True)
    return final


def assemble(folder, title, paths, fetch):
    archive = folder/(title+".zip")
    hashes = {}

    def append(stream, name, raw):
        member(name)
        info = ZipInfo(title+"/"+name, date_time=(2026, 12, 19, 0, 0, 0))
        info.create_system = 3
        info.external_attr = 0o100644 << 16
        stream.writestr(info, raw, compress_type=ZIP_DEFLATED, compresslevel=6)

    with ZipFile(archive, "w") as stream:
        for name in sorted(paths):
            member(name)
            raw = fetch(name)
            hashes[name] = hashed(raw)
            check(hashes[name] == paths[name], "stale input "+name)
            append(stream, name, raw)
        listing = "".join(f"{v}  {key}\n" for key, v in hashes.items()).encode()
        append(stream, "SHA256SUMS", listing)
        hashes["SHA256SUMS"] = hashed(listing)
    with ZipFile(archive) as stream:
        check(stream.namelist() == [title+"/"+key for key in hashes], "archive order")
        for key, digest in hashes.items():
            check(hashed(stream.read(title+"/"+key)) == digest, "damaged member "+key)
    checksum = archive.with_suffix(".zip.sha256")
    digest = hashed(archive.read_bytes())
    checksum.write_text(f"{digest}  {archive.name}\n")
    return archive, checksum, digest


def replay(archive, bundle, workers=1):
    with TemporaryDirectory(dir=archive.parent) as temp:
        with ZipFile(archive) as stream:
            stream.extractall(temp)
        work = Path(temp)/archive.stem

        def run(*cmd):
            subprocess.run(cmd, cwd=work, check=True)

        run("sha256sum", "--quiet", "-c", "SHA256SUMS")
        if bundle == "source":
            for command in NATIVE_BUILD:
                run(*command)
            run(sys.executable, "-I", "-B", "scripts/replay_ordinary.py", "--bin-dir", "build/native")
            run(sys.executable, "-I", "-B", "scripts/replay_ordinary.py", "--groups",
                "lean", "catalogue_lean", "--workers", str(workers))
        elif bundle in ("formal", "proofs"):
            run(sys.executable, "-I", "-B", "scripts/verify_formal_suite.py", "--saved", "export")
            run(sys.executable, "-I", "-B", "scripts/verify_formal_suite.py")
            for name in CONTROLS:
                run(sys.executable, "-I", "-B", "scripts/verify_"+name+".py")
            if bundle == "proofs":
                run(sys.executable, "-I", "-B", "scripts/catalogue_digits.py", "catalogue/starts.tsv")
                for mode in ("--saved", "--rebuild"):
                    run(sys.executable, "-I", "-B", "scripts/verify_catalogue_export.py", mode,
                        "catalogue", "--workers", str(workers))
        else:
            run(sys.executable, "-I", "-B", "scripts/verify_growth_export.py")
            run(sys.executable, "-I", "-B", "scripts/verify_growth_means.py")
        run("sha256sum", "--quiet", "-c", "SHA256SUMS")
        print("Verified clean extraction and replay", archive.name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", choices=("growth", "source", "formal", "proofs"))
    parser.add_argument("--output", type=Path, default=OUT)
    parser.add_argument("--artifacts", type=Path, default=OUT,
                        help="proofs mode needs checked joint-export and catalogue directories")
    parser.add_argument("--workers", type=int, default=1, help="concurrent catalogue batches")
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("at least one worker is required")
    if args.bundle == "source":
        paths = source_paths()
        info = source_notes()
        paths["LOCAL-REPLAY.md"] = hashed(info)
        archive = build(args.output, "LychrelF-research-"+content_tag(paths), paths,
                        lambda path: info if path == "LOCAL-REPLAY.md" else (ROOT/path).read_bytes())
    elif args.bundle == "proofs":
        files = proof_files(args.artifacts)
        paths = {k: hashed(v) for k, v in files.items()}
        archive = build(args.output, "LychrelF-proofs-"+content_tag(paths), paths, files.get)
    else:
        if args.bundle == "formal":
            script, collect, name = "verify_formal_suite", formal_files, "LychrelF-formal-179"
        else:
            script, collect, name = "verify_growth_export", growth_files, NAME
        with TemporaryDirectory() as tmp:
            subprocess.run([sys.executable, "-I", "-B", "scripts/"+script+".py",
                            "--keep", tmp], cwd=ROOT, check=True)
            files = collect(Path(tmp))
        archive = build(args.output, name, {k: hashed(v) for k, v in files.items()}, files.get)
    if args.replay:
        replay(archive, args.bundle, args.workers)


if __name__ == "__main__":
    main()
