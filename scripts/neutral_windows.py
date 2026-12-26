"""Extend all-winding center exclusions across any number of interior seams."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.alternating_strips import CENTER, compare  # noqa: E402
from scripts.native import executable  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.verify_temporal_center import CASES  # noqa: E402

REPORT = ROOT / "results/neutral_windows.json"


def neutral_edges(b, bits, c, select=None):
    """Allow a shift only on the designated alternating subset of overflows."""
    check(len(bits) == len(c) and set(bits+c) <= {"0", "1"} and
          bits.count("1") > 0 and bits.count("1") % 2 == 0, "aligned period")
    edges, expected = [], []
    h = 0
    for i, s in enumerate(bits):
        options = ["o"] if s == "0" else ["h"]
        if s == "1":
            if select is None and h % 2 == 0:
                options.append("l")
            if select is not None and h in select:
                options = ["l"]
            h += 1
        k = int(c[i])
        for mode in options:
            cut = (0, 0, (b if mode == "h" else 1)*k-1,
                   1-(b if mode == "l" else 1)*(1-k))
            expected.append((len(edges), b-1, b-1, *cut, 0, 0, (b-1)*k, (b-1)*(1-k)))
            edges.append((i, (i+1) % len(bits), mode, cut))
    return edges, expected


def certify(binary, center, key, depth):
    b, bits, c = key
    edges, expected = neutral_edges(b, bits, c)
    trace, tags = compare(binary, b, edges, depth)
    check(tags == expected, "possible seam defect")
    rows = [w for w in center["cases"] if (w["base"], w["overflow"], w.get("carries")) == key]
    check(sorted(w["parity"] for w in rows) == [0, 1], "both center parities needed")
    return dict(base=b, overflow=bits, carries=c, windows=trace,
                centers=[w["graph_sha256"] for w in rows])
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    center = json.loads(CENTER.read_text())
    with executable("alternating_strips", bin_dir=args.bin_dir) as exe:
        data = [certify(exe, center, CASES[i], d) for i, d in
                ((1, 4), (2, 4), (3, 6), (4, 6), (6, 14))]
    store(REPORT, dict(scope="Any positive multiple of these joint neutral patterns",
                       window_counts=["vertices", "edges", "cyclic_edges", "first_labels"],
                       cases=data), args.write)
    print("Checked", len(data), "neutral families at all seam positions")


if __name__ == "__main__":
    main()
