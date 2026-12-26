"""Check named Lean modules and read their statements back from Nanoda."""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import check  # noqa: E402


def verify(folder, modules, names, digits):
    folder = folder.resolve()
    folder.mkdir(parents=True, exist_ok=True)
    kernels = replay.Kernels(folder)
    kernels.common()
    paths = [ROOT/"formal"/(m+".lean") for m in replay.MODULES]
    for name, keys in modules:
        path = ROOT / "formal" / (name + ".lean")
        paths.append(path)
        (folder / path.name).write_bytes(path.read_bytes())
        kernels.compile(name, keys)
    source = paths[-1]
    archive = folder / (source.stem+".ndjson")
    with archive.open("wb") as out:
        kernels.run("leanexport", source.stem, "--", *names, out=out)
    cfg = folder / (source.stem+".json")
    cfg.write_text(json.dumps(dict(export_file_path=archive.name, permitted_axioms=replay.AXIOMS,
                                   unpermitted_axiom_hard_error=True, nat_extension=True,
                                   string_extension=True, print_success_message=True,
                                   pp_declars=names, pp_output_path="goals.txt",
                                   pp_options=dict(proofs=False, width=94))))
    (folder / "goals.txt").write_text("")
    msg = kernels.run("nanoda_bin", cfg)
    verified = re.fullmatch(r"Checked (\d+) declarations with no errors", msg)
    check(verified, msg[:300])
    readback = (folder / "goals.txt").read_text()
    check(re.findall(r"^theorem ([\w.]+)", readback, re.M) == names, "exported theorems")
    check("Lean default kernel accepts the solution" in
          kernels.run("leanchecker", "--from-export", archive), "export rejected")
    paths.append(digits)
    report = dict(inputs={str(p.relative_to(ROOT)): replay.digest(p) for p in paths},
                  export_sha256=replay.digest(archive), declarations_checked=int(verified[1]),
                  kernel_replay=["leanchecker", "nanoda_bin"], theorems=names)
    return report, readback
