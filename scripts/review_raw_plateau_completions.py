"""Review the saved P_11 counterexamples using digit-column arithmetic.

This is separate from the integer-formula validator and imports neither
the solver nor the raw-image libraries. All words are least significant first.
"""

from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def add_columns(columns, base, carry=0):
    digits = []
    for total in columns:
        carry, digit = divmod(total + carry, base)
        digits.append(digit)
    assert carry == 0
    return digits


def raw_step(word, base):
    n = len(word)
    columns = [word[0] + base - 1]
    columns.extend(word[i] + word[n-i] for i in range(1, n))
    columns.append(word[0] - 1)
    middle = add_columns(columns, base)
    return add_columns([x+y for x, y in zip(middle, reversed(middle))], base, 1)


def main():
    certificate = "results/raw_plateau_completion.json"
    report = json.loads((ROOT/certificate).read_text())
    rows = []
    for witness in report["witnesses"]:
        base = witness["base"]
        chain = witness["chain_least_first"]
        assert base == 1634 and len(chain) == 12
        for i, word in enumerate(chain):
            assert len(word) == 8+i and word[0] == 1
            assert all(type(d) is int and 0 <= d < base for d in word)
            if i:
                assert raw_step(chain[i-1], base) == word
        word = chain[-1]
        v = word[1:]
        sums = [x+y for x, y in zip(v, reversed(v))]
        assert sums[:3] == [base-3, base-1, base-1]
        assert sums[3] != base-1
        drive = int(sums[3] > base-1)
        following = raw_step(word, base)
        assert (v[0], v[-1]) == (base-4, 1)
        assert (following[1], following[-1]) == (base-5+drive, 1)
        rows.append({"first_word": chain[0], "final_word": word,
                     "radial_sums": sums[:len(sums)//2],
                     "folded_prefix": [[word[i], word[-1-i]] for i in range(4)],
                     "decision_depth": 3, "drive": drive,
                     "next_compressed_endpoints": [following[1], following[-1]]})
    assert rows[0]["folded_prefix"] == rows[1]["folded_prefix"]
    assert {r["drive"] for r in rows} == {0, 1}
    document = (ROOT/"docs/raw-plateau-completion.md").read_text()
    arrays = [json.loads(block.strip()) for block in re.findall(r"```text\n(.*?)```", document, re.S)]
    expected = [rows[0]["first_word"], rows[0]["final_word"], rows[0]["radial_sums"],
                rows[1]["first_word"], rows[1]["final_word"], rows[1]["radial_sums"]]
    assert arrays == expected
    bound = [certificate, "docs/raw-plateau-completion.md",
             "scripts/review_raw_plateau_completions.py"]
    result = {
        "status": "independent_digit_column_review_passed",
        "method": "Signed top-column raw addition followed by ordinary reverse-and-add with increment; no solver, integer-map validator, or recognizer imports.",
        "predecessor_maps": 22, "additional_successors": 2,
        "document_arrays_checked": len(arrays), "rows": rows,
        "conceptual_review": [
            "Eleven explicit low-one predecessor maps establish exact P_11 membership, including intermediate fixed-width leading zeros.",
            "Critical sums s_1=s_2=b-1 propagate the carry forced by s_3; hence the decision depth is exactly three.",
            "The outer sums b-3 give h_0=b-2 and h_last=b-3+d. Their sum modulo b is b-5+d.",
            "The shared width and four outer folded pairs cannot determine the next low compressed digit on this exact image class.",
            "The drive-zero successor still has compressed leading digit one, so stable endpoints fail forward preservation.",
            "Neither finite witness establishes reachability from 021. The existing orbit observation and the uniform depth-eight bound are not contradicted."
        ],
        "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in bound}
    }
    (ROOT/"results/raw_plateau_completion_review.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k: result[k] for k in ("status", "predecessor_maps", "additional_successors", "document_arrays_checked")}))


if __name__ == "__main__":
    main()
