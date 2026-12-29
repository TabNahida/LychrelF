"""Rebuild the 53-phase prefix proof and test both sharpness examples."""
from __future__ import annotations

import argparse
from functools import cache
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.decimal_53_long import DIGITS  # noqa: E402
from scripts.decimal_delay import edges  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT/"formal/DecimalPhase53.lean"
REPORT = ROOT/"results/decimal_phase53_lean.json"
PERIOD, LIMIT, DEPTH = 53, 55, 15
KEYS = ("separate", "fits", "showPhase", "samePhase", "fourteen", "fiftySix", "sharp")


def observe(word, width=3):
    return bytes(int(x)+int(y) for x, y in zip(word[:width], word[::-1][:width], strict=True))


def orbit(seed, steps):
    """Use ordinary decimal integers only on short examples."""
    word = seed
    for i in range(steps+1):
        yield observe(word)
        if i < steps:
            word = str(int(word)+int(word[::-1]))


def reference(word):
    # A convenient way to suggest the rows. Their validity for every completion
    # is proved by the branching check below, independently of this truncation.
    rows = tuple(orbit(word[:96]+word[-96:], PERIOD))
    check(rows[-1] == rows[0] and len(set(rows[:-1])) == PERIOD, "phase list")
    return rows[:-1]


def build(phases, anchor, end=LIMIT):
    """Return the reachable prefix DAG. Try discarding the last sum first."""
    @cache
    def need(t, q):
        if q[:3] != phases[t % len(phases)]:
            return None
        if t == end:
            return q[:3]
        if len(q) > 3:
            shorter = need(t, q[:-1])
            if shorter is not None:
                return shorter
        # Deliberately forget carry locks. Any actual carry is among these two.
        for _, dest, _ in edges(q):
            if need(t+1, dest) is None:
                return None
        return q

    nodes = {}

    def visit(t, q):
        prefix = need(t, q)
        check(prefix is not None, "uncovered carry choice")
        if t < end and (t, prefix) not in nodes:
            nodes[t, prefix] = tuple(visit(t+1, dst) for _, dst, _ in edges(prefix))
        return prefix

    check(visit(0, anchor) == anchor, "redundant initial sum")
    return nodes


def literal(q):
    return "["+",".join(map(str, q))+"]"


def generate(phases, anchor, nodes):
    table = ("def phases : List (List Nat) :=\n  ["+",\n   ".join(map(literal, phases))+
             "]\n\ndef anchor : List Nat := "+literal(anchor))
    names = {(LIMIT, phases[LIMIT % PERIOD]): "terminal"}
    lines = []
    for i, (t, q) in enumerate(sorted(nodes, reverse=True)):
        a, b = (names[t+1, z] for z in nodes[t, q])
        names[t, q] = f"e{i}"
        lines.append(f"private theorem e{i} : Fits {t} {literal(q)} :=\n"
                     f"  fork {a} {b} (by decide +kernel)")
    lines.append("\ntheorem fits : Fits 0 anchor := "+names[0, anchor])
    return table, "\n".join(lines)


def audit():
    word = DIGITS.read_text().strip()
    phases = reference(word)
    anchor = observe(word, DEPTH)
    nodes = build(phases, anchor)
    table, proof = generate(phases, anchor, nodes)
    source = LEAN.read_text()
    check(table in source and proof in source, "different generated proof")
    for depth, middle, step in [(14, "49", 53), (16, "", 56)]:
        x = word[:depth]+middle+word[-depth:]
        check(observe(x, depth) == observe(word, depth), "example sums")
        history = list(orbit(x, step))
        first = next((i for i, q in enumerate(history) if q != phases[i % PERIOD]), None)
        check(first == step and history[step] != history[step-PERIOD], "example timing")
        check("refine ⟨"+x+", by decide" in source, "different Lean example")
    return len(nodes)


def verify(write):
    from scripts import proof_replay as pr
    modules = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits",
               "MiddleFlat", "MiddleGrowth", "MiddleDefect", "MiddleBound", "MaximumWord",
               "MaximumFactor", "MaximumTime", "MaximumSplit", "MaximumCross", "GuardColumns",
               "GuardStep", "GuardReference", "GuardTime", "GuardFirst", "GuardCopy",
               "CopyColumns", "RunCertificate", "DecimalDelay", "EndAgreement", "DecimalPhase53")
    with TemporaryDirectory() as tmp:
        data = pr.verify(Path(tmp), modules, ["DecimalPhase53."+k for k in KEYS])
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in modules}
    store(REPORT, data, write)
    print("Replayed", data["declarations_checked"], "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write and not args.lean:
        parser.error("--write requires --lean")
    print("Checked", audit(), "branching nodes and two counterexamples")
    if args.lean:
        verify(args.write)


if __name__ == "__main__":
    main()
