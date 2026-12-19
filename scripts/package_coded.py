#!/usr/bin/env python3
"""Build and replay a local, version-pinned proof package. No publication calls."""
import argparse
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZIP_STORED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parents[1]
REV = "45c0a7e1795537237495476398fbc65dc23498c8"
TREE = "5da9776a7d4cd08182a16c378d2fa9ad2e5f5be7"
NAME = "LychrelF-coded-" + REV[:12]
TITLE = "LychrelF: verified reverse-and-add orbits in bases three and six"
PINNED = (
    "LICENSE", "formal/CodedLychrel.lean", "docs/ternary-lychrel.md", "docs/base6-orbits.md",
    "lychrelf/__init__.py", "lychrelf/ternary.py", "lychrelf/base6.py",
    "scripts/ternary_orbit.py", "scripts/base6_orbit.py", "scripts/verify_ternary.py",
    "scripts/verify_base6_orbits.py", "scripts/verify_coded_orbits.py",
    "results/base6_orbits.json", "results/coded_orbits.json", "results/coded_orbits_lean.json",
)
SUPPLEMENT = ("scripts/verify_coded_export.py", "results/coded_export.json",
              "results/software_heritage.json")
DISCLOSURE = (
    "OpenAI Codex was used extensively in exploring the constructions, writing mathematical "
    "arguments, implementing the searches and verifiers, formalizing proofs in Lean, checking "
    "the results and preparing documentation. The verification reports come from running the "
    "software. They do not establish priority, peer review or personal review by an author."
)
SUMMARY = (
    "Source, proofs and replay instructions for ordinary reverse-and-add. "
    "In base three a 63-trit seed reaches an infinite family with a 20-step return. "
    "In base six two families have 12-step returns. Finite words describe infinitely many "
    "disjoint forward trajectories in each base. Lean proves the universal statements. "
    "Python checks the arithmetic independently and Nanoda checks the exported proof terms. "
    "Global minimality, decimal existence and the status of 196 remain open here."
)


def require(value, message):
    if not value:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def readme():
    return f"""# {TITLE}

{SUMMARY}

## Where to start

Read [the elementary argument](docs/ternary-lychrel.md) or
[the base-six construction](docs/base6-orbits.md). The base-six
empty codes join the previously published trajectories described in
[Two Infinite Families of Base-6 Lychrel Numbers](https://doi.org/10.5281/zenodo.24706997).
The separation statement for nonempty reduced codes is essential.
The [Lean source](formal/CodedLychrel.lean) defines ordinary digits by
division. Palindromes are forbidden at every time including zero.

## Replay

From the unpacked directory with Python 3.10 or later, run

~~~sh
sha256sum -c SHA256SUMS
python3 -B scripts/verify_ternary.py
python3 -B scripts/verify_base6_orbits.py
python3 -B scripts/verify_coded_orbits.py
~~~

For the kernel checks use the installed release leanprover/lean4:v4.35.0
with elan. No Mathlib is needed. The saved version string records Linux
x86-64. Other platforms can run Lean directly and compare the axiom lists.

~~~sh
lean +leanprover/lean4:v4.35.0 formal/CodedLychrel.lean
python3 -B scripts/verify_coded_orbits.py --lean
python3 -B scripts/verify_coded_export.py
~~~

The last command requires the bundled leanchecker, leanexport and
nanoda_bin. It rebuilds the module, exports the 17 named results and
their dependencies, checks both kernels and runs two failure controls.
The [report](results/coded_export.json) lists the exact targets. The
arithmetic entrance to W(5) takes 55 steps. Lean joins a phase-four
word after 39 steps and then uses the all-times theorem. The finite
minimum-ancestor search, identifications with previous work and
enumerative formulas have separate arguments outside that theorem.

## Provenance

The pinned files listed in [provenance.json](provenance.json) are unchanged
from [the public revision](https://github.com/TabNahida/LychrelF/tree/{REV})
preserved as [swh:1:rev:{REV}](https://archive.softwareheritage.org/swh:1:rev:{REV}/).
The replay supplement and package metadata were added after this
revision. SHA256SUMS covers every other file in this package.
See [the source license](LICENSE).

## AI use

{DISCLOSURE}
""".encode()


def inputs():
    require(git("rev-parse", REV + "^{tree}").decode().strip() == TREE, "source tree")
    files = {path: git("cat-file", "blob", REV + ":" + path) for path in PINNED}
    files.update({path: (ROOT / path).read_bytes() for path in SUPPLEMENT})
    receipt = json.loads(files["results/software_heritage.json"])
    require((receipt["main"], receipt["revision_swhid"], receipt["directory_swhid"],
             receipt["save_task_status"], receipt["visit_status"]) ==
            (REV, "swh:1:rev:" + REV, "swh:1:dir:" + TREE, "succeeded", "full"), "receipt")
    proof = sha256(files["formal/CodedLychrel.lean"]).hexdigest()
    for key in ("coded_export", "coded_orbits", "coded_orbits_lean"):
        require(json.loads(files["results/" + key + ".json"])["lean_sha256"] == proof, key)
    files["README.md"] = readme()
    details = {"revision": REV, "git_tree": TREE, "pinned_files": PINNED, "supplement": SUPPLEMENT,
               "generated": ["README.md", "provenance.json", "SHA256SUMS"]}
    files["provenance.json"] = (json.dumps(details, indent=2) + "\n").encode()
    files["SHA256SUMS"] = "".join(
        f"{sha256(files[name]).hexdigest()}  {name}\n" for name in sorted(files)
    ).encode()
    return files


def write_zip(archive, files):
    # Store small text files verbatim to avoid zlib version differences.
    with ZipFile(archive, "w", compression=ZIP_STORED) as stream:
        for name in sorted(files):
            info = ZipInfo(NAME + "/" + name, date_time=(2026, 12, 19, 12, 12, 32))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            stream.writestr(info, files[name])


def verify_zip(archive, files, replay):
    with ZipFile(archive) as stream:
        require(stream.namelist() == [NAME + "/" + k for k in sorted(files)], "archive members")
        for name, data in files.items():
            require(stream.read(NAME + "/" + name) == data, "archive differs at " + name)
        if replay:
            with TemporaryDirectory() as tmp:
                stream.extractall(tmp)
                folder = Path(tmp) / NAME
                for script, *args in [("verify_ternary",), ("verify_base6_orbits",),
                                      ("verify_coded_orbits", "--lean"), ("verify_coded_export",)]:
                    subprocess.run([sys.executable, "-I", "-B", "scripts/" + script + ".py", *args],
                                   cwd=folder, check=True)
                for path, data in files.items():
                    require((folder / path).read_bytes() == data, "changed during replay " + path)


def metadata(creator):
    require(creator.count(",") == 1 and all(s.strip() for s in creator.split(",")),
            "use Family name, Given names")
    source = "https://archive.softwareheritage.org/swh:1:rev:" + REV + "/"
    description = (f"<p>{escape(SUMMARY)}</p><p>Includes a selection of files from "
                   f'<a href="{source}">the archived revision</a> and a separate replay supplement. '
                   'The empty base-six codes meet the <a href="https://doi.org/10.5281/zenodo.24706997">'
                   f"previously published families</a>.</p><p>AI use. {escape(DISCLOSURE)}</p>")
    return {"metadata": {"title": TITLE, "upload_type": "software", "version": REV[:12] + "-replay1",
                         "creators": [{"name": creator}], "description": description,
                         "access_right": "open", "license": "gpl-3.0-only",
                         "keywords": ["Lychrel numbers", "reverse and add", "Lean 4",
                                      "formal verification", "palindromes"]}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "build/release")
    parser.add_argument("--creator", help="optional name for the separate local metadata draft")
    parser.add_argument("--replay", action="store_true", help="recheck the extracted bundle")
    args = parser.parse_args()
    files = inputs()
    args.output.mkdir(parents=True, exist_ok=True)
    archive = args.output / (NAME + ".zip")
    with TemporaryDirectory(dir=args.output) as tmp:
        staged = Path(tmp) / archive.name
        write_zip(staged, files)
        verify_zip(staged, files, args.replay)
        sha = sha256(staged.read_bytes()).hexdigest()
        staged.replace(archive)
    archive.with_suffix(".zip.sha256").write_text(sha + "  " + archive.name + "\n")
    if args.creator:
        (args.output / "zenodo.draft.json").write_text(json.dumps(metadata(args.creator), indent=2) + "\n")
    print(f"{len(files)} files, {sha}  {archive}")


if __name__ == "__main__":
    main()
