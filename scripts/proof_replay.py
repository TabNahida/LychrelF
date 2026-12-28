"""Compile a list of modules, replay the named exports and reject a modified proof."""
import json
import re
import shutil

from scripts import verify_catalogue_export as replay
from scripts.return_seeds import check

ROOT = replay.ROOT


def negative(k, proof, options, target):
    """Change one exported proof term while retaining the theorem statement."""
    folder = k.folder
    damaged = folder/"damaged.ndjson"
    names = {0: ""}
    numeral = None
    count = 0
    with proof.open("rb") as src, damaged.open("wb") as out:
        for raw in src:
            obj = json.loads(raw)
            if "in" in obj:
                tag = obj.get("str") or obj["num"]
                parent = names[tag["pre"]]
                part = str(tag.get("str", tag.get("i")))
                names[obj["in"]] = parent+"."+part if parent else part
            if obj.get("natVal") == "0" and numeral is None:
                numeral = obj["ie"]
            if "thm" in obj and names[obj["thm"]["name"]] == target:
                check(numeral is not None, "missing zero")
                obj["thm"]["value"] = numeral
                raw = (json.dumps(obj)+"\n").encode()
                count += 1
            out.write(raw)
    check(count == 1, "missing or repeated theorem")
    cfg = folder/"negative.json"
    cfg.write_text(json.dumps(dict(options, export_file_path=damaged.name)))
    k.run("nanoda_bin", cfg, reject="assertion failed: self.def_eq")
    k.run("leanchecker", "--from-export", damaged,
          reject=f"declaration type mismatch, '{target}'")
    damaged.unlink()


def verify(folder, modules, keys, *, axioms=None):
    folder = folder.resolve()
    folder.mkdir(exist_ok=True, parents=True)
    k = replay.Kernels(folder)
    for name in modules:
        path = folder/(name+".lean")
        shutil.copyfile(ROOT/"formal"/path.name, path)
        k.compile(name)
    return verify_export(k, modules[-1], keys, axioms=axioms)


def verify_export(k, module, keys, *, axioms=None):
    """Recheck the whole dependency closure, including generated modules."""
    # Some constructive proofs omit choice. Allow only an explicitly narrower set.
    if axioms is None:
        axioms = replay.AXIOMS
    check(set(axioms) <= set(replay.AXIOMS), "unexpected permitted axiom")
    folder, target = k.folder, keys[0]
    proof = folder/(module+".ndjson")
    with proof.open("wb") as out:
        k.run("leanexport", module, "--", *keys, out=out)
    terms = folder/"statements.txt"
    terms.write_text("")
    cfg = folder/"config.json"
    options = dict(permitted_axioms=axioms, unpermitted_axiom_hard_error=True,
                   nat_extension=True, string_extension=True, print_success_message=True)
    cfg.write_text(json.dumps(dict(options, export_file_path=proof.name, pp_declars=keys,
                              pp_output_path=terms.name, pp_options=dict(proofs=False, width=120))))
    msg = k.run("nanoda_bin", cfg)
    result = re.fullmatch(r"Checked (\d+) declarations with no errors", msg)
    check(result, msg[:1000])
    statements = terms.read_text()
    check(re.findall(r"^theorem ([\w.]+)", statements, re.M) == keys, "theorem list")
    check(sorted(re.findall(r"^axiom ([\w.]+?)(?:\.\{| )", statements, re.M))
          == sorted(axioms), "axiom list")
    msg = k.run("leanchecker", "--from-export", proof)
    check("Lean default kernel accepts the solution" in msg, msg)
    negative(k, proof, options, target)
    return dict(toolchain=replay.TOOLCHAIN, declarations_checked=int(result[1]),
                kernel_replay=["leanchecker", "nanoda_bin"], export_sha256=replay.digest(proof),
                wrong_proof_rejected_by_both=target, statements=statements.strip().splitlines())
