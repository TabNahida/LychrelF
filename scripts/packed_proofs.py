"""Generate and verify explicit Lean Lychrel statements from the four-step survey."""
from __future__ import annotations

from collections import deque
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import catalogue_terms as ct, four_survey, verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import check, fingerprint, value  # noqa: E402

DEPENDENCIES = {"PackedDigits": ["PackedDigits.convert_correct"],
                "PackedRuns": ["PackedRuns.checked"], "SlotLiteral": None}
PREAMBLE = """import PackedRuns
import SlotLiteral

open Coded RunCertificate
namespace Catalogue
set_option maxHeartbeats 0
set_option exponentiation.threshold 33554432
set_option maxRecDepth 65536
"""


def constant(n):
    return '(slots% "' + format(n, 'x') + '")'


def statement(r, seed):
    b = r["base"]
    u = (b-1).bit_length()
    check(fingerprint(seed) == r["seed_sha256"] and len(seed) == r["length"], "starting digits")
    rows = four_survey.phases(four_survey.job_for(r), seed)
    w = r["width"]
    if r["growth"] == 1:
        # Return twice so the single repeated digit splits into two equal runs.
        rows += [(x[:w]+(a,)+x[w:], a, a) for x, a, _ in rows]
    def row(x, a, c):
        l = len(x)-2*w
        def packed(v):
            return constant(ct.number(1 << u, v))
        fields = [str(w), str((w-1).bit_length()), str(l), str(max(0, l-1).bit_length()),
                  packed(x[:w]), str(a), packed(x[w:-w]), str(c), packed(x[-w:])]
        return "⟨" + ", ".join(fields) + "⟩"
    first, *other = (row(*t) for t in rows)
    terms = ",\n  ".join(other)
    return f"""
noncomputable def start{b} : Row := {first}
noncomputable def rest{b} : List Row := [
  {terms}]

theorem base{b} : Lychrel (b := {constant(b)}) (by decide) {constant(ct.number(b, seed))} := by
  exact PackedRuns.checked (b:={b}) (u:={u}) (h:=1) (first:=start{b}) (xs:=rest{b})
    (by decide) (by decide) (by decide +kernel) 0

#print axioms base{b}
"""


def number(expressions, i):
    """Read a slots% result without evaluating any user-defined declaration."""
    def parse(k, depth):
        check(depth < 64, "literal too deep")
        x = expressions[k]
        if isinstance(x, str):
            check(len(x) <= 1234, "large leaf")
            return replay.integer(x)
        f, r = x
        h, l = expressions[f]
        check(expressions[h] == "Nat.add", "expected addition")
        shift, n = expressions[r]
        name, high = expressions[shift]
        check(expressions[name] == "Nat.shiftLeft", "expected left shift")
        size = replay.integer(expressions[n])
        check(0 < size <= 33554432, "invalid shift")
        low = parse(l, depth+1)
        check(low.bit_length() <= size, "overlapping pieces")
        return low + (parse(high, depth+1) << size)
    return parse(i, 0)


def inspect_proof(path, expected):
    """Check the exported goal for every base and select a negative control."""
    names, expr, axioms, found = {0: ""}, {}, set(), set()
    edit = sort = None
    with path.open("rb") as stream:
        header = json.loads(stream.readline())["meta"]
        while True:
            pos = stream.tell()
            raw = stream.readline()
            if not raw:
                break
            item = json.loads(raw)
            if "in" in item:
                tag = item.get("str") or item["num"]
                name = str(tag.get("str", tag.get("i")))
                parent = names[tag["pre"]]
                names[item["in"]] = parent+"."+name if parent else name
            if "app" in item:
                expr[item["ie"]] = item["app"]["fn"], item["app"]["arg"]
            if "const" in item:
                expr[item["ie"]] = names[item["const"]["name"]]
            if "natVal" in item:
                expr[item["ie"]] = item["natVal"]
            if "sort" in item and sort is None:
                sort = item["ie"]
            if "axiom" in item:
                axioms.add(names[item["axiom"]["name"]])
            if "thm" not in item:
                continue
            t = item["thm"]
            name = names[t["name"]]
            if not re.fullmatch(r"Catalogue\.base[0-9]+", name):
                continue
            f, n = expr[t["type"]]
            g, _ = expr[f]
            goal, base = expr[g]
            b = number(expr, base)
            check(expr[goal] == "Coded.Lychrel" and name == replay.target(b) and
                  not t["levelParams"] and b not in found and b in expected,
                  "unexpected theorem")
            check(number(expr, n) == expected[b], f"wrong exported seed at base {b}")
            found.add(b)
            if edit is None:
                check(sort is not None and sort != t["value"], "control")
                t["value"] = sort
                edit = name, pos, len(raw), (json.dumps(item)+"\n").encode()
    check(found == set(expected) and edit and axioms == set(replay.AXIOMS), "theorems or axioms")
    check(not any(x.startswith(("SlotLiteral.", "HexLiteral.")) for x in names.values()),
          "parser in proof")
    return header, edit


def verify(kernels, name, expected, controls):
    folder = kernels.folder
    archive = folder/(name+".ndjson")
    header, edit = inspect_proof(archive, expected)
    config = folder/(name+".json")
    options = dict(export_file_path=archive.name, permitted_axioms=replay.AXIOMS,
                   unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                   print_success_message=True)
    goals = folder/(name+".txt")
    goals.write_text("")
    keys = ["PackedDigits.convert_correct", "PackedRuns.checked"]
    config.write_text(json.dumps(dict(options, pp_declars=keys, pp_output_path=goals.name,
                                     pp_options=dict(proofs=False, width=94))))
    message = kernels.run("nanoda_bin", config)
    checked = re.fullmatch(r"Checked (\d+) declarations with no errors", message)
    check(checked, message[:300])
    check(re.findall(r"^theorem ([\w.]+)", goals.read_text(), re.M) == keys, "unreadable checker")
    check("Lean default kernel accepts the solution" in
          kernels.run("leanchecker", "--from-export", archive), "export replay")
    report = dict(bases=list(expected), declarations_checked=int(checked[1]), export=header,
                  source_sha256=replay.digest(folder/(name+".lean")),
                  export_sha256=replay.digest(archive), kernel_replay=["leanchecker", "nanoda_bin"])
    if controls:
        who, pos, length, replacement = edit
        bad = folder/(name+".bad.ndjson")
        text = archive.read_bytes()
        bad.write_bytes(text[:pos]+replacement+text[pos+length:])
        try:
            cfg = folder/(name+".negative.json")
            cfg.write_text(json.dumps(dict(options, export_file_path=bad.name)))
            kernels.run("nanoda_bin", cfg, reject="assertion failed: self.def_eq")
            kernels.run("leanchecker", "--from-export", bad,
                        reject=f"declaration type mismatch, '{who}'")
        finally:
            bad.unlink(missing_ok=True)
        report["wrong_proof_rejected_by_both"] = who
    print("Verified explicit seeds", list(expected), flush=True)
    return report


def modules(entries):
    batch = []
    length = 0
    for r, seed in entries:
        if batch and length+len(seed) > 350000:
            yield batch
            batch, length = [], 0
        batch.append((r, seed))
        length += len(seed)
    if batch:
        yield batch


def formal(folder, data, workers, region=four_survey.ORIGINAL):
    folder.mkdir(parents=True, exist_ok=True)
    kernels = replay.Kernels(folder)
    kernels.common()
    inputs = ["formal/"+m+".lean" for m in (*replay.MODULES, *DEPENDENCIES)]
    for key, goals in DEPENDENCIES.items():
        (folder/(key+".lean")).write_bytes((ROOT/"formal"/(key+".lean")).read_bytes())
        kernels.compile(key, goals)

    def proof(j, batch):
        name = f"{region.prefix}{j:03}"
        text = PREAMBLE+"".join(statement(*t) for t in batch)+"\nend Catalogue\n"
        (folder/(name+".lean")).write_text(text)
        expected = {r["base"]: value(r["base"], seed) for r, seed in batch}
        kernels.export(name, list(expected))
        return name, verify(kernels, name, expected, j == 1)

    # Do not queue all multi-megabyte digit lists at once.
    reports, tasks = {}, deque()
    with ThreadPoolExecutor(workers) as pool:
        entries = four_survey.read(data["entries"], path=region.residues)
        for j, group in enumerate(modules(entries), 1):
            tasks.append(pool.submit(proof, j, group))
            if len(tasks) >= workers:
                name, report = tasks.popleft().result()
                reports[name] = report
        while tasks:
            name, report = tasks.popleft().result()
            reports[name] = report
    check([b for m in reports.values() for b in m["bases"]] ==
          [r["base"] for r in data["entries"]], "proof coverage")
    return dict(inputs={p: replay.digest(ROOT/p) for p in inputs},
                digit_index_sha256=replay.digest(region.report), modules=reports)
