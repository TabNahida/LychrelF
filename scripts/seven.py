"""Base-seven time windows. Rebuild the five strips, then optionally
check the raw C++ graphs or replay the exported Lean proofs in both kernels.
"""
from __future__ import annotations

import argparse
from itertools import product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

LENGTHS = (12, 9, 8, 7, 3)
MODULES = (*replay.MODULES[:4], "MiddleDigits", "SevenEnds", "SevenGraph", "SevenStrip",
           "SevenStripData", "SevenAlternation", "SevenExtreme", "SevenWindow",
           "SevenLength", "SevenObstruction", "SevenShapes")
KEYS = ["Seven."+key for key in (
    "Strip.verify", "Frame.extreme_bound", "Frame.alternating_bound", "window_bound",
    "orbit_bound", "escapes", "length_bounds", "interruption", "recurrent", "fractions",
    "Shape.impossible", "no_return")]


def initial():
    """The vertex encodes the alternating digit and the outer digit sum."""
    for i, d in enumerate((2, 4)):
        for s, f in product(range(1, 13), range(2)):
            g, digit = divmod(s+f, 7)
            end = s % 7 + (1 if g else digit)
            c, out = divmod(2*d, 7)
            yield 13*i+s, 13*(1-i)+end, g, c, out+1 if g else c, False


def extend(edges, first):
    """Lift a time edge by guessing the new input digit sum and low carry."""
    for u, v, g, c, w, mark in edges:
        for q, a in product(range(13), range(2)):
            hi, x = divmod(q+a, 7)
            if hi != c:
                continue
            if g:
                h, rem = divmod(q+1-w, 7)
                if rem or h not in (0, 1):
                    continue
                options = [(y, y+1-h) for y in range(7)]
            else:
                h, y = divmod(q+w, 7)
                options = [(y, h)]
            for y, z in options:
                changed = (a, z) != (c, w) if first else mark
                yield 13*u+q, 13*v+x+y, g, a, z, changed


def prune(raw):
    """The colour of a vertex certifies that its removal is safe.

    Colour 0 has no prefix. Colour 3 has a prefix but no suffix.
    For the remaining vertices, 1 has an exterior prefix and 2 does not.
    """
    left = [{e[0] for e in raw[0]}]
    for edges in raw:
        left.append({v for u, v, *_ in edges if u in left[-1]})
    right = [{e[1] for e in raw[-1]}]
    for edges in reversed(raw):
        right.append({u for u, v, *_ in edges if v in right[-1]})
    live = [a & b for a, b in zip(left, reversed(right))]
    names = [{v: i for i, v in enumerate(sorted(us))} for us in live]
    codes, path = [], []
    exterior = live[0]
    for t, us in enumerate(left):
        row = 0
        for u in us:
            if u in live[t]:
                x = (1 if u in exterior else 2) + 4*names[t][u]
            else:
                x = 3
            check(x < 2**16, "strip colour overflow")
            row += x << (16*u)
        codes.append(row)
        if t < len(raw):
            keep = [e for e in raw[t] if e[0] in live[t] and e[1] in live[t+1]]
            exterior = {v for u, v, g, c, w, _ in keep if u in exterior and c == 0 and w == g}
            path.append([(names[t][u], names[t+1][v], *rest) for u, v, *rest in keep])
    check(not exterior, "an exterior path survives")
    return codes, path, sum(map(len, live))


def blocks():
    path = [sorted(set(initial())) for _ in range(LENGTHS[0])]
    check(len(path[0]) == 36, "root count")
    for i, n in enumerate(LENGTHS, 1):
        raw = [[e for e in extend(edges, first=i == 1) if i != 1 or t != 7 or e[-1]]
               for t, edges in enumerate(path[:n])]
        codes, path, vertices = prune(raw)
        check(bool(vertices) == (i < len(LENGTHS)), "last strip")
        yield codes, dict(layer=i, transitions=n, tested_edges=sum(map(len, raw)),
                          retained_edges=sum(map(len, path)), retained_vertices=vertices)


def source(tables):
    text = """import SevenStrip

/-! The certificate checks a marked transition with seven preceding
and four following transitions. See SevenStrip for the bit layout. -/
namespace Seven.Strip
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000

"""
    for codes, row in tables:
        values = ",\n  ".join(f"0x{c:X}" for c in codes)
        text += f'def b{row["layer"]} : Block := ⟨{row["transitions"]},[\n  {values}]⟩\n\n'
    text += """def tables := [b1,b2,b3,b4,b5]

theorem verify : inspect first 12 tables = true := by
  decide +kernel

-- Erasing the first colour table must be detected.
example : inspect first 12 [{ b1 with codes := [] },b2,b3,b4,b5] = false := by
  decide +kernel

#print axioms Seven.Strip.verify
end Seven.Strip
"""
    return text


def raw_graph(executable):
    data = subprocess.check_output([executable], text=True)
    result = []
    for i, line in enumerate(data.splitlines(), 1):
        layer, size, total, tested, marks, *margins = map(int, line.split())
        check(i == layer and len(margins) == 12 and margins[7] <= 4, "raw graph")
        check(size == 26*13**i and total == 482*13**(i-1), "raw lift size")
        result.append(dict(layer=i, vertex_slots=size, edges=total,
                           exterior_only=i < 5, tested=tested, marked=marks,
                           minimum_right_margin_capped_at_12=margins))
    check(len(result) == 5, "incomplete raw graph")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, help="path to the xmake seven_layers binary")
    parser.add_argument("--lean", action="store_true", help="compile and check both kernels")
    parser.add_argument("--keep", type=Path, help="directory to retain exports")
    parser.add_argument("--write", action="store_true", help="regenerate certificates and reports")
    args = parser.parse_args()
    if args.keep and not args.lean:
        parser.error("--keep requires --lean")
    tables = list(blocks())
    lean = ROOT/"formal/SevenStripData.lean"
    text = source(tables)
    if args.write:
        lean.write_text(text)
    else:
        check(lean.read_text() == text, "the colour tables changed")
    inputs = {name: replay.digest(ROOT/"formal"/(name+".lean")) for name in MODULES}
    result = dict(base=7, first_mark=7, before=7, after=4, strips=[r for _, r in tables],
                  sources=inputs, native_source=replay.digest(ROOT/"scripts/seven_layers.cpp"))
    store(ROOT/"results/seven.json", result, args.write)
    print("Verified", sum(r["tested_edges"] for _, r in tables), "strip edges")
    if args.native:
        graph = raw_graph(args.native)
        store(ROOT/"results/seven_raw.json", graph, args.write)
        print("Raw layer 5:", graph[-1]["edges"], "edges")
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(args.keep or Path(tmp), MODULES, KEYS)
        store(ROOT/"results/seven_lean.json", proof, args.write)
        print("Checked", proof["declarations_checked"], "declarations and both negative controls")


if __name__ == "__main__":
    main()
