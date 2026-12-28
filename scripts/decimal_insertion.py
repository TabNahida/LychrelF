"""Check a 21-digit central insertion after 53 decimal reverse-and-add steps."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.end_witness import Witness  # noqa: E402

DIGITS = ROOT/"results/decimal_49618.txt"
REPORT = ROOT/"results/decimal_insertion_lean.json"
WIDTH = 49618
BITS = "01001010100101000100010101001001110000111000110000101"
INSERTION = "347325672487426662275"
WITNESS = Witness(10, WIDTH, 99236, BITS, "", "DecimalCentralInsertion", "insert",
                  "decimal_insertion", DIGITS, REPORT, segment=3, insertion=INSERTION)

if __name__ == "__main__":
    WITNESS.run()
