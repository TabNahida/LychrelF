"""Check 55,143 matching decimal pairs at a distance of 53 additions."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.end_witness import Witness  # noqa: E402

DIGITS = ROOT/"results/decimal_55143.txt"
REPORT = ROOT/"results/decimal_53_record_lean.json"
WIDTH = 55143
BITS = "01010100101000100010101001001110000111000110000101010"
WITNESS = Witness(10, WIDTH, 110299, BITS, "8890", "DecimalReturn55143", "fiftyThree",
                  "decimal_53_record", DIGITS, REPORT, segment=3)

if __name__ == "__main__":
    WITNESS.run()
