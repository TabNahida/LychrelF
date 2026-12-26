"""Check the 41-step base-7 witness and its Lean proof."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.end_witness import Witness  # noqa: E402

DIGITS = ROOT/"results/seven_3160.txt"
REPORT = ROOT/"results/seven_record_lean.json"
WIDTH = 3160
BITS = "00010100010100010100010110001010010100101"
WITNESS = Witness(7, WIDTH, 6365, BITS, "6240", "SevenRecord", "fortyOne",
                  "seven_record", DIGITS, REPORT)
record = WITNESS.record

if __name__ == "__main__":
    WITNESS.run()
