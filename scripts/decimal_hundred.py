"""Check a decimal visit forest from a palindromic starting term.

CPU checks are always run. --cuda also requests the separate, bit-based CUDA
checker.  The short control cases include a label near the 37th sum.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_bounds as db  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

SPAN = 100
VISITS = 12
REPORT = db.RESULT / "hundred.json"
LATEST = 105


def report(span):
    return REPORT if span == SPAN else db.RESULT / f"window_{span}.json"


def generate(path, span, previous):
    """Reuse an earlier tree for discovery. The full output is always audited."""
    check(not path.exists(), "refusing to overwrite an existing forest")
    check(SPAN <= span <= LATEST and (previous is None) == (span == SPAN),
          "supply the preceding forest when extending")
    path.parent.mkdir(parents=True, exist_ok=True)
    if previous is None:
        db.run("decimal_window", VISITS, SPAN, 565_000_000, "even", output=path)
    else:
        saved = json.loads(report(span-1).read_text())
        digest = db.digest(previous)
        check(all(saved[k] == v for k, v in digest.items()), "wrong preceding forest")
        budget = 1_000_000_000 if span >= 105 else 900_000_000
        db.run("decimal_window", VISITS, span, budget, "even", "--extend",
               source=previous, output=path)


def readers(cuda):
    yield "audit_decimal_window"
    if cuda:
        yield "cuda_window"


def validate(path, visits, target, cuda=False):
    reports = [db.run(binary, path, visits, target, "even") for binary in readers(cuda)]
    return parse_reports(reports, db.digest(path), visits, target)


def parse_reports(reports, digest, visits, target):
    check(len(set(reports)) == 1, "CPU and GPU disagree")
    *lines, result = reports[0].splitlines()
    name, value = result.split()
    check(name == "even" and int(value) >= target, "insufficient time on even sums")
    fields = ("index", "bound", "branches", "leaves", "depth", "edge_checks")
    rows = [dict(zip(fields, map(int, line.split()), strict=True)) for line in lines]
    check(len(rows) == visits, "missing level")
    for i, r in enumerate(rows, 1):
        check(r["index"] == i and r["leaves"] == 18*r["branches"], "size of tree")
        check(1 <= r["depth"] <= 37 and 0 <= r["edge_checks"] <= 2*r["leaves"], "tests")
    check(sum(r["branches"]+r["leaves"] for r in rows) == digest["bytes"], "coverage")
    return dict(**digest, levels=rows, from_palindrome=int(value))


def deep_case(k, last=2):
    # Follow repeated sum 18. At the innermost leaf the price of two
    # is valid for two visits. Four fails the local inequality.
    return b"\xff"+bytes([2])*17+(b"\xff"+bytes([2])*18)*(k-1)+bytes([last])


def controls(work, cuda=False):
    path = work / "even-demo.bin"
    db.run("decimal_window", 9, 15, 500, "even", output=path)
    seen = validate(path, 9, 15, cuda)
    data = path.read_bytes()
    check(db.small_forest(data, 9) == db.EARLY[:9], "unconditional minima")
    check(db.small_forest(data, 9, even=True)[-1] == seen["from_palindrome"] == 15,
          "even-sum minimum")
    check(db.trace(10001, 15)[1] == [0, 1, 2, 3, 5, 8, 9, 10, 11, 15], "attainment")
    start, new, same = [work / (name+".bin") for name in ("start", "new", "same")]
    db.run("decimal_window", 9, 14, 500, "even", output=start)
    db.run("decimal_window", 9, 15, 500, "even", "--extend", source=start, output=new)
    validate(new, 9, 15, cuda)
    check(db.small_forest(new.read_bytes(), 9, even=True)[-1] == 15, "extended forest")
    db.run("decimal_window", 9, 15, 500, "even", "--extend", source=new, output=same)
    check(same.read_bytes() == new.read_bytes(), "stable extension")
    for bad in (data[:-1], data+b"\0", b"\0"+data[1:], data[:1]+b"\xe0"+data[2:]):
        start.write_bytes(bad)
        try:
            db.run("decimal_window", 9, 15, 500, "even", "--extend", source=start)
        except ValueError:
            pass
        else:
            raise ValueError("invalid extension accepted")
    first = b"\xff" + bytes([1])*18
    path = work / "even-control.bin"
    path.write_bytes(first + deep_case(37))
    check(validate(path, 2, 2, cuda)["levels"][-1]["depth"] == 37, "last position")
    damaged = [
        (data, (9, 16, "even")), (data, (9, 15)), (data[:-1], (9, 15, "even")),
        (data+b"\0", (9, 15, "even")), (first+deep_case(38), (2, 2, "even")),
        (first+deep_case(37, 4), (2, 2, "even")), (first+deep_case(2, 224), (2, 2, "even")),
    ]
    for content, args in damaged:
        path.write_bytes(content)
        for binary in readers(cuda):
            try:
                db.run(binary, path, *args)
            except ValueError:
                pass
            else:
                raise ValueError(binary+" accepted a failed control")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--generate", type=Path, help="create a new large forest here and audit it")
    mode.add_argument("--forest", type=Path, help="audit an existing large forest")
    parser.add_argument("--cuda", action="store_true", help="also verify using CUDA")
    parser.add_argument("--write", action="store_true", help="replace the report after auditing")
    parser.add_argument("--span", type=int, default=SPAN, choices=range(SPAN, LATEST+1))
    parser.add_argument("--previous", type=Path, help="preceding forest for --generate above 100")
    args = parser.parse_args()
    if args.previous and not args.generate:
        parser.error("--previous requires --generate")
    with TemporaryDirectory() as folder:
        controls(Path(folder), args.cuda)
    print("Checked the 15-step example, depth 37, extension and negative controls.")
    path = args.generate or args.forest
    if path is None:
        return
    if args.generate:
        generate(path, args.span, args.previous)
    result = validate(path, VISITS, args.span, args.cuda)
    check([r["bound"] for r in result["levels"]] == [*db.EARLY[:-1], 53], "root bounds")
    store(report(args.span), result, args.write)
    print("Any", result["from_palindrome"], "successive decimal terms have at most", VISITS, "hits.")


if __name__ == "__main__":
    main()
