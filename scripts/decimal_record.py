"""Check the 34-step base-10 witness and its Lean proof."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.end_witness import Witness  # noqa: E402

DIGITS = ROOT/"results/decimal_21144.txt"
REPORT = ROOT/"results/decimal_record_lean.json"
WIDTH = 21144
BITS = "0101010010101001010001010101001001"
WITNESS = Witness(10, WIDTH, 42340, BITS, "3099", "DecimalRecord", "thirtyFour",
                  "decimal_record", DIGITS, REPORT)
record = WITNESS.record

if __name__ == "__main__":
    WITNESS.run()
