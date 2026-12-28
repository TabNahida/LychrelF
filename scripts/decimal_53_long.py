"""Check 50,036 matching decimal pairs at a distance of 53 additions."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.end_witness import Witness  # noqa: E402

DIGITS = ROOT/"results/decimal_50036.txt"
REPORT = ROOT/"results/decimal_53_long_lean.json"
WIDTH = 50036
BITS = "00010101001010100101000100010101001001110000111000110"
WITNESS = Witness(10, WIDTH, 100078, BITS, "0666", "DecimalLongReturn", "fiftyThree",
                  "decimal_53_long", DIGITS, REPORT, segment=3)

if __name__ == "__main__":
    WITNESS.run()
