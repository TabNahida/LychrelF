"""Check the 53-step base-10 witness and its Lean proof."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.end_witness import Witness  # noqa: E402

DIGITS = ROOT/"results/decimal_21276.txt"
REPORT = ROOT/"results/decimal_53_lean.json"
WIDTH = 21276
BITS = "01010010011100001110001100001010100101010010100010001"
WITNESS = Witness(10, WIDTH, 42615, BITS, "0063", "DecimalFiftyThree", "fiftyThree",
                  "decimal_53", DIGITS, REPORT)
record = WITNESS.record

if __name__ == "__main__":
    WITNESS.run()
