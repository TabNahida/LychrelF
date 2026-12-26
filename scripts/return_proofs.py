"""Generate, check, export and replay the unbounded binary-code theorems."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import return_codes as codes, verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import certify, check, store, value  # noqa: E402

REPORT = ROOT/"results/return_proofs.json"
COMMON = ["ReturnCode.count", "ReturnCode.exact_merge"]
RECURRENCE = "ReturnCensus.recurrence"


def frames(data):
    """Peel the four blocks from one orbit. Lean checks both loops and
    both initial run lengths. No computed carry is trusted as a premise.
    """
    b, d, w = data["base"], data["inserted_digit"], data["schedule"]
    paths = codes.decode(data)
    lengths = [len(paths[k]) for k in codes.LABELS]
    seed = codes.assemble(paths, "01", d)
    _, phases = certify(b, w, d, seed)
    for i, (s, e) in enumerate(phases):
        x = 0
        pairs = []
        for length in lengths:
            pairs.append((s[x:x+length], s[len(s)-x-length:len(s)-x]))
            x += length
        left, right = pairs[0]
        nxt = phases[(i+1) % len(w)][0]
        width = len(left)
        a = value(b, left)+value(b, right[::-1])-b**int(w[i])*value(b, nxt[:width])
        v, residue = divmod(value(b, right)+value(b, left[::-1])-value(b, nxt[-width:]), b**width)
        check(not residue and v >= 0, "exterior carry")
        yield pairs, (e, int(w[i]), max(a, 0), v, max(-a, 0))


def keys(b):
    return [f"Codes{b}.{name}" for name in ("safe", "returns", "merge_iff", "number", "classes")]


def source(row):
    b = row["base"]
    p, g = len(row["schedule"]), row["schedule"].count("1")

    def pair(x):
        return "⟨"+",".join("word ["+",".join(map(str, y))+"]" for y in x)+"⟩"

    def frame(blocks, nums):
        return "⟨"+",\n  ".join(map(pair, blocks))+",\n  "+", ".join(map(str, nums))+"⟩"

    out = f"""import ReturnCensus

set_option maxHeartbeats 0
set_option maxRecDepth 8000
namespace Codes{b}
open ReturnCode Coded

def word (x : List Nat) : Word {b} := x.map (fun t => ⟨t % {b}, Nat.mod_lt _ (by decide)⟩)
"""
    for i, (pairs, numbers) in enumerate(frames(row)):
        out += f"\ndef row{i} : Frame {b} := {frame(pairs, numbers)}\n"
    out += f"\ndef table (i : Fin {p}) : Frame {b} :=\n  "
    out += "\n  ".join(f"if i.val = {i} then row{i} else" for i in range(p-1))+f" row{p-1}\n"
    out += f"""
theorem certificate : Cycle table {g} := by decide +kernel

theorem safe (w : Bits) (k : Nat) : Lychrel (b:={b}) (by decide) ((table 0).num k w) :=
  avoids _ certificate w k

theorem returns (w : Bits) (k : Nat) :
    iterate (b:={b}) (by decide) ((table 0).num k w) {p} = (table 0).num (k+{g}) w :=
  cycle_step _ certificate w k

theorem merge_iff (x y : Bits) (k l : Nat) :
    Merge (b:={b}) (by decide) ((table 0).num k x) ((table 0).num l y) ↔
      x = y ∧ k % {g} = l % {g} :=
  exact_merge _ certificate x y k l

theorem number : Count (b:={b}) (by decide) {row["initial_width"]} {row["digits_per_bit"]} :=
  count _ certificate

theorem classes : ReturnCensus.Census (b:={b}) (by decide) table
    {row["initial_width"]} {2*row["pairs"]["A"]} {2*row["pairs"]["B"]} {g} :=
  ReturnCensus.census _ certificate (by decide +kernel)

"""
    return out+"".join(f"#print axioms {key}\n" for key in keys(b))+f"end Codes{b}\n"


def validate(folder, row):
    b = row["base"]
    name = f"Codes{b}"
    k = replay.Kernels(folder)
    path = folder/(name+".lean")
    path.write_text(source(row))
    k.compile(name, keys(b))
    export = folder/(name+".ndjson")
    with export.open("wb") as out:
        k.run("leanexport", name, "--", *keys(b), RECURRENCE, out=out)
    text = folder/(name+".txt")
    text.write_text("")
    config = folder/(name+".json")
    config.write_text(json.dumps(dict(
        export_file_path=export.name, permitted_axioms=replay.AXIOMS,
        unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
        print_success_message=True, pp_declars=[*keys(b), RECURRENCE], pp_output_path=text.name,
        pp_options=dict(proofs=False, width=140))))
    msg = k.run("nanoda_bin", config)
    ok = re.fullmatch(r"Checked (\d+) declarations with no errors", msg)
    check(ok, msg[:1000])
    statements = text.read_text()
    check(re.findall(r"^theorem ([\w.]+)", statements, re.M) == [*keys(b), RECURRENCE],
          "exported declarations")
    msg = k.run("leanchecker", "--from-export", export)
    check("Lean default kernel accepts the solution" in msg, msg)
    print(f"Checked {b} in both kernels", flush=True)
    return dict(base=b, declarations_checked=int(ok[1]), theorems=keys(b),
                source_sha256=replay.digest(path), export_sha256=replay.digest(export),
                statements=statements.strip().splitlines())


def run(folder, rows, jobs):
    folder = folder.resolve()
    folder.mkdir(exist_ok=True, parents=True)
    kernels = replay.Kernels(folder)
    for name in ("CodedLychrel", "ReturnCode", "ReturnCensus"):
        path = folder/(name+".lean")
        shutil.copyfile(ROOT/"formal"/path.name, path)
        kernels.compile(name, COMMON if name == "ReturnCode" else None)
    with ThreadPoolExecutor(jobs) as pool:
        return list(pool.map(lambda r: validate(folder, r), rows))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path, help="retain the Lean sources, exports and statements")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--saved", action="store_true", help="check source hashes without replay")
    args = parser.parse_args()
    if args.jobs < 1 or args.saved and (args.write or args.keep):
        parser.error("positive --jobs required, --saved excludes --write and --keep")
    rows = codes.verify()
    if args.saved:
        entries = json.loads(REPORT.read_bytes())["entries"]
    else:
        with TemporaryDirectory() as tmp:
            entries = run(args.keep or Path(tmp), rows, args.jobs)
    check(len(rows) == len(entries), "coverage")
    for row, entry in zip(rows, entries):
        check(entry["base"] == row["base"] and entry["theorems"] == keys(row["base"]) and
              entry["source_sha256"] == sha256(source(row).encode()).hexdigest(), "source mismatch")
    inputs = {str(p.relative_to(ROOT)): replay.digest(p) for p in (
        ROOT/"formal/CodedLychrel.lean", ROOT/"formal/ReturnCode.lean",
        ROOT/"formal/ReturnCensus.lean", codes.REPORT)}
    store(REPORT, dict(inputs=inputs, kernel_replay=["leanchecker", "nanoda_bin"], entries=entries),
          args.write)
    print("Checked sources for", len(rows), "binary-code families")


if __name__ == "__main__":
    main()
