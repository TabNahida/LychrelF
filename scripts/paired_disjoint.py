"""Check the two inequivalent seven-step families in base 295."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import paired_seeds as seeds, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

KEYS = ["RunInvariant.linear", "RunInvariant.obstruction", "RunInvariant.periodic",
        "RunInvariant.disjoint", "PairedSeven.families", "PairedSeven.separate"]
REPORT = ROOT / "results/paired_disjoint.json"


def inputs():
    rows, terms = [], []
    for job, word in zip(seeds.targets(), seeds.read(), strict=True):
        if job[0] != 295:
            continue
        row = seeds.certify(job, word)
        row["sum"] = sum(len(x) for x, a in seeds.phases(job, word))
        rows.append(row)
        terms.append(seeds.theorem(job, word).split("theorem base295")[0].strip())
    check([r["parity"] for r in rows] == [0, 1] and rows[0]["sum"] % 2 != rows[1]["sum"] % 2,
          "phase-width invariant")
    return rows, terms


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--keep", type=Path)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    rows, terms = inputs()
    for name, term in zip(["PairedExamples", "PairedSeven"], terms, strict=True):
        check(term in (ROOT / "formal" / (name+".lean")).read_text(), "phase tables")
    modules = (*seeds.replay.MODULES, "PairedExamples", "RunInvariant", "PairedSeven")
    with TemporaryDirectory() as tmp:
        record = proof_replay.verify(args.keep or Path(tmp), modules, KEYS)
    store(REPORT, dict(entries=rows, **record), args.write)
    print("Disjoint in base 295, window sums", *(r["sum"] for r in rows))


if __name__ == "__main__":
    main()
