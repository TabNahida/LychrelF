"""Check second-image preservation of the established larger-base cores."""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.repeated_core_images import ExactCoreImageLanguage, NextCoreImageLanguage, language_contains


def main():
    sources = [ROOT/"results/extended_base_shell_families.json",
               ROOT/"results/base1286_shell_family.json"]
    controls = []
    for row in json.loads(sources[0].read_text())["records"]:
        path = row["core_accepting_path"]
        controls.extend(((row["base"], path["width"], int(path["value"])),
                         (row["base"], path["width"]+1, int(path["first_image"]))))
    large = json.loads(sources[1].read_text())
    for key in ("W", "F_W"):
        word = large["central_digits_most_first"][key]
        value = 0
        for digit in word:
            value = 1286*value+digit
        controls.append((1286, len(word), value))
    languages, records = {}, []
    for base, width, value in controls:
        if base not in languages:
            languages[base] = NextCoreImageLanguage(ExactCoreImageLanguage(base))
        assert language_contains(languages[base], value, width)
        records.append({"base": base, "width": width, "value": str(value),
                        "accepted_by_second_image": True})
    result = {"status": "all_extended_positive_controls_preserved", "records": records,
              "source_sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                                for path in sources}}
    (ROOT/"results/repeated_core_image_extended_controls.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "positive_core_phases": len(records)}))


if __name__ == "__main__":
    main()
