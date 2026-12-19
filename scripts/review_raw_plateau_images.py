"""Independent scalar check of fixed-depth raw plateau image membership.

Enumerate all low-one inputs at their actual widths, follow integer F
without normalization, and compare every low-one target word. This checks
both center parities and raw-depth conventions, independently of the
folded carry formulas. It is finite evidence, not an all-width proof.
"""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.raw_plateau_images import contains_digits, raw_plateau_language


def digits(value, base, width):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return result


def reverse(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base * result + digit
    assert value == 0
    return result


def scalar_image(value, base, width):
    intermediate = value + base * reverse(value, base, width) + base - 1 - base ** width
    if not 0 <= intermediate < base ** (width + 1):
        return None
    image = intermediate + reverse(intermediate, base, width + 1) + 1
    return image if 0 <= image < base ** (width + 1) else None


def audit(base, depth, maximum_width=6):
    language = raw_plateau_language(base, depth)
    rows = []
    for width in range(2, maximum_width + 1):
        input_width, expected = width - depth, set()
        if input_width > 0:
            for value in range(1, base ** input_width, base):
                for phase in range(depth):
                    value = scalar_image(value, base, input_width + phase)
                    if value is None or value % base != 1:
                        break
                else:
                    expected.add(value)
        actual = {value for value in range(1, base ** width, base)
                  if contains_digits(language, digits(value, base, width))}
        assert actual == expected, (base, depth, width, actual ^ expected)
        rows.append({"output_width": width, "input_width": input_width,
                     "low_one_targets_checked": base ** (width - 1),
                     "accepted_targets": len(actual)})
    return {"base": base, "raw_predecessor_depth": depth, "widths": rows}


def main():
    rows = [audit(base, depth) for base in (3, 6) for depth in (1, 2, 3)]
    sources = ("lychrelf/raw_plateau_images.py", "lychrelf/repeated_core_images.py",
               "lychrelf/core_exact_image.py", "lychrelf/core_image_language.py",
               "scripts/review_raw_plateau_images.py")
    report = {"status": "independent_scalar_raw_plateau_image_membership_verified",
              "scope": "Exact finite membership comparison in two small bases, depths 1..3 and output widths 2..6; no normalization, padding closure, or all-width inference from these examples.",
              "sources_sha256": {path: sha256((ROOT / path).read_bytes()).hexdigest() for path in sources},
              "low_one_targets_checked": sum(w["low_one_targets_checked"] for r in rows for w in r["widths"]),
              "rows": rows}
    (ROOT / "results/raw_plateau_image_review.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "low_one_targets_checked": report["low_one_targets_checked"]}))


if __name__ == "__main__":
    main()
