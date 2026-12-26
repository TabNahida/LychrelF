"""Replay the cut-level congruences for all normalized neutral returns at period four."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay  # noqa: E402
from scripts.return_seeds import store  # noqa: E402

MODULES = ("NeutralFour", "NeutralStart", "NeutralEven", "NeutralOdd", "NeutralOutside",
           "Neutral26A", "Neutral26B", "NeutralResidues")
KEYS = ("NeutralFour.residues", "NeutralFour.isolate26")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = proof_replay.verify(args.keep or Path(tmp), MODULES, list(KEYS))
    store(ROOT / "results/neutral_residues.json", report, args.write)
    print("Replayed", report["declarations_checked"], "declarations including", *KEYS)


if __name__ == "__main__":
    main()
