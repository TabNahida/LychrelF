"""Two disjoint Lychrel trajectories from width 6,155 in base 5954.

No inverse search is needed for verification. --search uses deep_profiles
to find the entrances again. --lean checks the disjointness and the full
width ray from the actual starting integers, including time zero.
"""
from __future__ import annotations

import argparse
from io import BytesIO
from pathlib import Path
from shutil import copyfile
from subprocess import check_output
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import deep_centers as core, proof_replay  # noqa: E402
from scripts.return_seeds import check, fingerprint, step, store  # noqa: E402

DIGITS = ROOT/"results/deep_starts.txt"
REPORT = ROOT/"results/deep_starts.json"
LEAN = ROOT/"results/deep_starts_lean.json"
NAME = "DeepStarts"
EXTRA = ("PowerBases", "PowerAncestors", "PowerCount", "EvenEntrance", "PositiveSteps",
         "PalEntrance", "MiddleDigits", "WidthRay", "StrideGap")
KEYS = [NAME+"."+k for k in ("left", "right", "apart", "everyWidth")]
BASE, WIDTH, AT = 5954, 6155, 959
TEMPLATE = r"""import DeepCenters01
import StrideGap
import WidthRay

namespace DeepStarts
open Coded Ordinary RunCertificate PalEntrance Catalogue
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 262144

theorem hb : 1 < 5954 := by decide
def first : Nat := $LEFT
def second : Nat := $RIGHT
def member (i : Nat) := start5954.num 5954 i

theorem valid : chain 5954 2 start5954 start5954 rest5954 = true := by
  decide +kernel

theorem left : width 5954 first = 6155 ∧ orbit 5954 first 5 = member 0 ∧ Lychrel hb first := by
  have ok : route 5954 13 (member 0) [6155,6156,6156,6157,6157] first = true := by
    decide +kernel
  exact ⟨(sized_ok hb (d:=13) (w:=6155) (x:=first) (by decide +kernel)).2.1,
    route_ok hb ok (checked hb valid 0)⟩

theorem right : width 5954 second = 6155 ∧ orbit 5954 second 9 = member 1 ∧ Lychrel hb second := by
  have ok : route 5954 13 (member 1) [6155,6156,6156,6157,6157,6158,6158,6159,6159]
      second = true := by decide +kernel
  exact ⟨(sized_ok hb (d:=13) (w:=6155) (x:=second) (by decide +kernel)).2.1,
    route_ok hb ok (checked hb valid 1)⟩

theorem apart (u v : Nat) : orbit 5954 first u ≠ orbit 5954 second v := by
  have split := StrideGap.separate hb valid 3 (by decide) (by decide +kernel) (by decide +kernel)
  rw [orbit_eq hb, orbit_eq hb]
  exact StrideGap.pull hb left.2.1 right.2.1 split u v

theorem everyWidth (d : Nat) (hd : 6155 ≤ d) :
    ∃ x y, width 5954 x = d ∧ width 5954 y = d ∧ Lychrel hb x ∧ Lychrel hb y ∧
      ∀ i j, orbit 5954 x i ≠ orbit 5954 y j := by
  have e1 : Middle.width hb first = 6155 := (width_eq hb first).symm.trans left.1
  have e2 : Middle.width hb second = 6155 := (width_eq hb second).symm.trans right.1
  obtain ⟨u,_,l,sl⟩ := WidthRay.strict hb left.2.2 (k:=13) (d:=d)
    (by decide) (by rwa [e1])
  obtain ⟨v,_,r,sr⟩ := WidthRay.strict hb right.2.2 (k:=13) (d:=d)
    (by decide) (by rwa [e2])
  refine ⟨_,_,(width_eq hb _).trans l,(width_eq hb _).trans r,sl,sr,?_⟩
  intro i j
  rw [← WidthRay.add (b:=5954), ← WidthRay.add (b:=5954)]
  exact apart _ _

#print axioms left
#print axioms right
#print axioms apart
#print axioms everyWidth
end DeepStarts
"""


def targets():
    """Return W(0) and its phase four with one padding pair removed."""
    b, w = BASE, AT
    job, = core.JOBS
    x, = core.read()
    check(job == (b, "01"*4, "01"*4, 0, w, 2120), "reference changed")
    y = core.pairs.phases(job,x)[4][0]
    check(y[w] == b-1 and y[-1-w] == 0, "missing pair")
    return x, y[:w]+y[w+1:-w-1]+y[-w:]


def search(folder):
    data = "".join(f"{BASE} {len(x)} "+" ".join(map(str,x))+"\n" for x in targets())
    lines = check_output([folder/"deep_profiles"], text=True, input=data).splitlines()
    return [tuple(map(int, line.split())) for line in lines]


def read():
    return [tuple(map(int, line.split(","))) for line in DIGITS.read_text().splitlines()]


def verify(roots, write=False):
    b = BASE
    first, fourth = targets()
    out = BytesIO()
    entries = []
    for i, (x, target) in enumerate(zip(roots, (first,fourth), strict=True)):
        check(len(x) == WIDTH and all(0 <= v < b for v in x), "word")
        # No possible incoming edge. An overflow would start with one.
        # Without growth the first digit is at least the last digit.
        check(1 < x[0] < x[-1], "root obstruction")
        out.write((",".join(map(str,x))+"\n").encode())
        y = x
        widths = []
        for t in range(5+4*i):
            if t == 5:
                check(y == target, "intermediate entry")
            check(len(y) == WIDTH+(t+1)//2 and y[0] != y[-1], "entrance")
            widths.append(len(y))
            y = step(b,y)
        check(y == core.pairs.insert(first,AT,b-1,b,i), "wrong family member")
        entries.append(dict(line=i+1, length=len(x), first=x[0], last=x[-1],
                            seed_sha256=fingerprint(x), widths=widths,
                            at_five=fingerprint(target), parameter=i))
    check(first != fourth, "coincident trajectories")
    if write:
        DIGITS.write_bytes(out.getvalue())
    check(out.getvalue() == DIGITS.read_bytes(), "entrance lines")
    store(REPORT, dict(base=b,starting_width=WIDTH,entries=entries), write)


def source(roots):
    left, right = [core.pairs.ct.literal(core.pairs.ct.number(BASE,x)) for x in roots]
    return TEMPLATE.replace("$LEFT",left).replace("$RIGHT",right)


def report(folder, result):
    digest = core.replay.digest
    return dict(sources={m:digest(folder/(m+".lean")) for m in
                         (*core.replay.MODULES, *EXTRA, core.NAME, NAME)},
                inputs={p.name:digest(p) for p in (core.REPORT, REPORT)}, proof=result)


def formal(folder, roots):
    folder.mkdir(parents=True, exist_ok=True)
    k = core.replay.Kernels(folder)
    k.common()
    for m in EXTRA:
        copyfile(ROOT/"formal"/(m+".lean"), folder/(m+".lean"))
        k.compile(m)
    (folder/(core.NAME+".lean")).write_text(core.source(core.read()))
    k.compile(core.NAME, ["Catalogue.base5954"])
    (folder/(NAME+".lean")).write_text(source(roots))
    k.compile(NAME, KEYS)
    return report(folder, proof_replay.verify_export(k, NAME, KEYS))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    p.add_argument("--search", action="store_true")
    p.add_argument("--lean", action="store_true")
    p.add_argument("--keep", type=Path)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    if args.keep and not args.lean:
        p.error("--keep needs --lean")
    if args.write and not (args.search or args.lean):
        p.error("--write needs --search or --lean")
    roots = search(args.bin_dir) if args.search else read()
    core.verify(core.read())
    verify(roots, args.search and args.write)
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, formal(args.keep or Path(tmp), roots), args.write)
    print("Verified both 6155-digit entrances")


if __name__ == "__main__":
    main()
