"""Regenerate the long base-4073906 proof using independent reversal lemmas."""
from __future__ import annotations

import argparse
import gzip
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, verify_catalogue_export as replay  # noqa: E402
from scripts.catalogue_terms import literal, number  # noqa: E402
from scripts.paired_seeds import phases  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

DIGITS = ROOT / "results/base4073906_seed_digits.txt.gz"
REPORT = ROOT / "results/block_seed.json"
JOB = (4073906, "0101", "0101", 0, 791970, 9)
KEYS = ["BlockReverse.Good.joinGood", "BlockReverse.edge",
        "BlockReverse.checkFour", "BlockSeed.avoid"]


class BlockKernels(replay.Kernels):
    """The full 1.58-million-digit export can take more than one hour."""

    def run(self, prog, *args, out=None, reject=None):
        task = subprocess.run([self.tools/prog, *args], cwd=self.folder, env=self.env,
                              stdout=out or subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True, timeout=4*3600)
        msg = ((task.stdout or "")+task.stderr).strip()
        ok = task.returncode == 0 if reject is None else task.returncode > 0 and reject in msg
        check(ok, f"{prog} {args[:2]} returned {task.returncode}\n{msg[:1200]}")
        return msg


def data():
    with gzip.open(DIGITS, "rb") as f:
        return tuple(map(int, f))


def source(imports, lines):
    header = ["import "+m for m in imports] + [
        "import HexLiteral", "import BlockReverse", "",
        "open BlockReverse RunCertificate", "namespace BlockSeed",
        "set_option maxHeartbeats 0", "set_option exponentiation.threshold 2097152",
        "set_option maxRecDepth 8192", ""]
    return "\n".join(header + lines + ["", "end BlockSeed", ""])


def tree(lines, name, b, d, names):
    level = 0
    check(len(names) and len(names).bit_count() == 1, "unbalanced tree")
    while len(names) > 1:
        parents = []
        for j in range(0, len(names), 2):
            a, c = names[j:j+2]
            label = f"{name}H{level}N{j//2}"
            lines.extend([f"def {label} : Block := join {b} {d} {a} {c}",
                          f"theorem {label}Ok : Good {b} {d+1} {label} :=",
                          f"  Good.joinGood (by decide) {a}Ok {c}Ok"])
            parents.append(label)
        names = parents
        d += 1
        level += 1
    return names[0]


def modules(job, digits, leaf=13, levels=3):
    """The four ends and all four centers are obtained by ordinary addition."""
    b, schedule, carries, _, w, _ = job
    check(schedule == carries == "0101", "orientation")
    rows = phases(job, digits)
    d = (w-1).bit_length()
    check(0 <= leaf <= d and 0 <= levels <= d-leaf, "leaf depth")
    imports, full, ends = [], [], []
    for phase in range(2):
        u, v = rows[phase][0], rows[phase+2][0]
        check(u[:w] == v[:w] and u[-w:] == v[-w:], "exterior did not repeat")
        for tag, word in zip(("A", "B") if not phase else ("C", "D"), (u[:w], u[-w:])):
            padded = (0,)*((1 << d)-w)+word
            nodes = []
            for j in range(1 << (d-leaf-levels)):
                name = f"Piece{tag}{j:02d}"
                left = j << (leaf+levels)
                if left + (1 << (leaf+levels)) <= len(padded)-w:
                    full.extend([f"def {name} : Block := ⟨0,0⟩",
                                 f"theorem {name}Ok : Good {b} {leaf+levels} {name} :=",
                                 f"  BlockReverse.zero (by decide) {leaf+levels}"])
                    nodes.append(name)
                    continue
                fields, names = [], []
                for i in range(1 << levels):
                    start = left + (i << leaf)
                    part = padded[start:start+(1 << leaf)]
                    local = f"{name}L{i}"
                    front, back = literal(number(b, part)), literal(number(b, part[::-1]))
                    fields.append(f"def {local} : Block := ⟨{front},{back}⟩")
                    fields.append(f"theorem {local}Ok : Good {b} {leaf} {local} := by decide +kernel")
                    names.append(local)
                nodes.append(tree(fields, name, b, leaf, names))
                imports.append(name)
                yield name, source([], fields)
            ends.append(tree(full, f"Outer{tag}", b, leaf+levels, nodes))
    for i, (word, r) in enumerate(rows):
        x, y = ends[2*(i % 2):2*(i % 2)+2]
        center = word[w:-w]
        l, z = len(center), literal(number(b, center))
        full.append(f"def phase{i} : Phase := ⟨{w},{d},{x},{y},{r},{l},{(l-1).bit_length()},{z},{b-1-r}⟩")
    for i in range(4):
        x, y = ends[2*(i % 2):2*(i % 2)+2]
        full.extend([
            f"theorem follows{i} : phase{i}.row.legal {b} ∧",
            f"    Follows {b} {int(i==3)} phase{i}.row phase{(i+1)%4}.row :=",
            f"  edge (p:=phase{i}) {x}Ok {y}Ok (by decide +kernel)", ""])
    full.extend(["theorem avoid (k : Nat) :",
                 f"    Coded.Lychrel (b:={b}) (by decide) (phase0.row.num {b} k) :=",
                 "  checkFour (by decide) phase0 phase1 phase2 phase3",
                 "    follows0 follows1 follows2 follows3 k", "",
                 "#print axioms avoid"])
    yield "BlockExample", source(imports, full)


def record(kernels, plan):
    """Bind the proof to the input and to every generated module."""
    sources = {}
    for name, src in plan:
        key = sha256(src.encode()).hexdigest()
        check(replay.digest(kernels.folder/(name+".lean")) == key, "changed module")
        sources[name] = key
    proof = proof_replay.verify_export(kernels, "BlockExample", KEYS)
    return dict(base=JOB[0], digits=2*(JOB[-1]+JOB[-2]), width=JOB[-2],
                input_sha256=replay.digest(DIGITS),
                checker_sha256=replay.digest(ROOT/"formal/BlockReverse.lean"),
                generated=sources, **proof)


def verify(folder, write):
    k = BlockKernels(folder)
    folder.mkdir(exist_ok=True, parents=True)
    k.common()
    shutil.copyfile(ROOT/"formal/BlockReverse.lean", folder/"BlockReverse.lean")
    k.compile("BlockReverse")
    plan = list(modules(JOB, data()))
    for name, text in plan:
        (folder/(name+".lean")).write_text(text)
        k.compile(name, ["BlockSeed.avoid"] if name == "BlockExample" else None)
        print("Replayed", name, flush=True)
    result = record(k, plan)
    store(REPORT, result, write)
    print("Checked", result["declarations_checked"], "declarations for base", result["base"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        verify(args.keep or Path(tmp), args.write)


if __name__ == "__main__":
    main()
