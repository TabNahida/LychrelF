"""Full Lychrel membership on digit pairs encoding two finite sets.

Lean covers arbitrary list lengths in bases 3, 6, 9, 11, 13 and all powers of two.
This script checks finite restrictions by ordinary integer addition and
rebuilds the concrete phase tables.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass, replace
from functools import cache
from itertools import product
import json
from pathlib import Path
import re
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import intersection13, intersection_bands as bands, intersection_widths as widths  # noqa: E402
from scripts import intersection_power_widths as powers  # noqa: E402
from scripts import verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import check, store, step, value  # noqa: E402


@dataclass(frozen=True)
class RunTarget:
    """Explicit two-run destination for certificates outside the original table."""
    period: int
    left: tuple[int, ...]
    high: int
    middle: tuple[int, ...]
    low: int
    right: tuple[int, ...]

    def word(self, k):
        return self.left+(self.high,)*k+self.middle+(self.low,)*k+self.right

@dataclass(frozen=True)
class Encoding:
    steps: int
    prefix: tuple[int, ...]
    high: tuple[tuple[int, ...], tuple[int, ...]]
    low: tuple[tuple[int, ...], tuple[int, ...]]
    core: tuple[int, ...]
    parameter: int
    runs: bool = False
    destination: RunTarget | None = None

    @property
    def size(self):
        return len(self.high[0])

    @property
    def width(self):
        return 2*len(self.prefix)+len(self.core)


def nums(s):
    return tuple(int(d, 16) for d in s)


def fixed(steps, prefix, high, low, core, mid, k):
    # Both halves of each tile are written from outside to inside.
    return Encoding(steps, nums(prefix), tuple(map(nums, high)), tuple(map(nums, low)),
                    nums(core+mid)+(0,)*len(core), k)


SPECS = {
    2: fixed(10, "1011001100", ("010011100", "011011100"), ("000000000", "001000000"),
             "011011", "0", 16),
    3: fixed(10, "1010211", ("0110211", "0200211"), ("0010000", "0100000"),
             "0220212120211221101000122000000201", "", 1),
    4: fixed(10, "12222130", ("02002320", "02032320"), ("00000000", "00030000"),
             "12022", "1", 12),
    6: fixed(10, "252220350", ("1040230350", "1241511350"), ("0000020000", "0201301000"),
             "25334355302000152004002152435305230035123500030124033411204", "1", 0),
    8: fixed(9, "52725546262030223", ("20232723", "27232723"), ("00000000", "07000000"),
             "7607071564705", "1", 29),
    9: fixed(9, "2036214770210254776476670011577874135702570100325552277",
             ("6227762277", "6338862277"), ("0000000000", "0111100000"), "4454554207", "", 17),
    11: fixed(6, "3698746123", ("133123", "099023"), ("100100", "066000"),
              "1A068376A13117998822473", "", 6),
    13: fixed(10, "2CAA6703C2CC208327A85853262C3AC32C1A688367619C6A140483840483",
              ("740473", "6B6B63"), ("100010", "076700"), "", "4", 0),
}
# Period, phase, outer width and core length of the paired family at that phase.
PAIRED = {3: (20, 0, 7, 72), 6: (12, 0, 9, 123), 9: (10, 3, 46, 7), 11: (6, 0, 7, 42),
          13: (20, 4, 60, 4)}
REPORT = ROOT/"results/intersection.json"
LEAN = ROOT/"results/intersection_lean.json"
MODULES = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
           "RunCertificate", "PowerBases", "PowerAncestors", "PowerCount",
           "EvenEntrance", "PositiveSteps", "Intersection", "IntersectionDifference", "SetRuns",
           "IntersectionCarry", "SetThirteen")
COMMON = ["Intersection."+k for k in ("arrival", "after_two", "reduction",
                                      "restrict", "states", "nonregular")]
DIFFERENCE = ["Intersection.diagonal", "Intersection.Diagonal.cover", "Intersection.Diagonal.nonregular"]
RUNS = ["SetRuns."+k for k in ("number", "safe", "trajectory")]
POWERS = ["SetPowers."+k for k in ("plan", "trajectory", "cut", "large", "difference", "languages")]
MATRIX = ["IntersectionMatrix."+k for k in
          ("exact_kernel", "disjoint_kernel", "middle", "diagonal", "unfolding", "cover")]
WIDTH_BASES = (*widths.BLOCKS, *bands.BASES)
EXTRA = ("AffineRows", "SetPowers", "IntersectionMatrix", "IntersectionWidth", "WidthRuns",
         *("WidthBase"+str(b) for b in WIDTH_BASES), "AffineWidth", "WidthPowers", "WidthAll")


def spec(b):
    if b in SPECS:
        return SPECS[b]
    check(b >= 16 and b & (b-1) == 0, "expected a power of two, 3, 6, 9, 11 or 13")
    prefix = (6, b-11, b-6, 13, 2)
    left = ((b-11, b-7, 6, 2, *prefix[1:]), (b-13, b-1, 0, 4, *prefix[1:]))
    right = ((2, 0, 6, 0, 0, 0, 0, 0), (0, 6, 0, 2, 0, 0, 0, 0))
    core = (b-11, b-2, 1, 10, b-7, b-1)+(0,)*6
    return Encoding(b.bit_length()+3, prefix, left, right, core, 9)


def encode(b, x, y, model=None):
    """x and y are equal-length bit strings, first bit on each side outermost."""
    check(len(x) == len(y) and set(x+y) <= {"0", "1"}, "two bit strings of equal length required")
    s = model or spec(b)
    high = tuple(d for i in x for d in s.high[int(i)])
    low = tuple(d for i in y for d in s.low[int(i)])
    return s.prefix+high+s.core+low[::-1]+(0,)*len(s.prefix)


@cache
def paired_target(b):
    if b == 13:
        # AX has growth three per ten steps. Two periods allow us to
        # regard one growing middle as two equal runs of the same digit.
        from lychrelf.base13 import base13_word
        x = nums(base13_word(13))
        for _ in range(4):
            x = step(13, x)
        return x[:60], 8, x[60:-60], 8, x[-60:]
    if b == 6:
        # A different centre from the shortest examples in paired_periods.json.
        # The 12-step return of this particular centre is checked from scratch.
        core = ("000000000023031104334412335032012114530434110440342553425145"
                "555540424400234045010335135411205235433214433511125230555555555")
        return nums("522240000"), 0, nums(core), 5, nums("555543214")
    # Select the already published run family independently of the trajectory table.
    period, phase, width, length = PAIRED[b]
    rows = json.loads((ROOT/"results/paired_periods.json").read_bytes())["rows"]
    found = [p["example"]["phases"][phase] for r in rows
             if r["base"] == b and r["period"] == period
             for cut in r["neutral"] for p in cut["centers"] if "example" in p
             and len(p["example"]["phases"][phase][0]) == width
             and len(p["example"]["phases"][phase][2]) == length]
    check(len(found) == 1, "ambiguous paired family")
    l, d, c, r = found[0]
    return nums(l), d, nums(c), b-1-d, nums(r)


def target(b, k, model=None):
    if model and model.destination:
        return model.destination.word(k)
    if b in PAIRED:
        if model and model.runs:
            l, d, c, e, r = bands.target(b, len(model.core) % 2, nums)
        else:
            l, d, c, e, r = paired_target(b)
        if b == 13 and model:
            c = (8,)*(len(model.core)+3)
        return l+(d,)*k+c+(e,)*k+r
    return (1, 0)+(b-1,)*(k+1)+(b-2, b-1)+(0,)*(k+2)


def digits(b, x):
    out = []
    while x:
        x, d = divmod(x, b)
        out.append(d)
    return tuple(reversed(out))


def display(b, word):
    return "".join(map(str, word)) if b < 10 else list(word)


def inspect(b, x, y, model=None):
    """No reliance on the bit test when computing the actual visit times."""
    model = model or spec(b)
    s = encode(b, x, y, model)
    d, h, k0 = model.steps, model.size, model.parameter
    initial = n = value(b, s)
    visits = []
    for t in range(d+1):
        r = value(b, digits(b, n)[::-1])
        if r == n:
            visits.append(t)
        if t < d:
            n += r
    intersect = any(i == j == "1" for i, j in zip(x, y))
    check(visits == ([] if intersect else [1]), "incorrect palindrome trace")
    a = digits(b, n)
    k = k0+h*len(x)
    check(a == target(b, k, model), "unexpected arrival")
    result = dict(base=b, x=x, y=y, input=display(b, s), visits=visits,
                  step=d, parameter=k, target=display(b, a), lychrel=intersect)
    if initial.bit_length() <= 2048:
        result["integer"] = initial
    return result


def trace(b, model=None):
    """Use all four tiles once, then peel out each row of the phase table."""
    model = model or spec(b)
    d, n, h = model.steps, len(model.prefix), model.size
    y = encode(b, "0011", "0101", model)
    empty = encode(b, "", "", model)
    frames, coeffs = [], []
    for t in range(d+1):
        ends = y[:n], y[-n:]
        blocks = [(y[i:i+h], y[len(y)-i-h:len(y)-i]) for i in range(n, n+4*h, h)]
        core = y[n+4*h:-n-4*h]
        check(ends[0]+core+ends[1] == empty, "nonlocal ends")
        if t == d:
            k = model.parameter
            check(empty == target(b, k, model) and y == target(b, k+4*h, model), "terminal words")
            check(all(z == blocks[0] for z in blocks)
                  and all(len(set(w)) == 1 for w in blocks[0]), "terminal tile")
            frames.append((ends, blocks, core))
            break
        frames.append((ends, blocks, core))
        nxt = step(b, y)
        a = b**(len(nxt)-len(y))
        left, right = ends
        u = value(b, left)+value(b, right[::-1])-a*value(b, nxt[:n])
        v, rem = divmod(value(b, right)+value(b, left[::-1])-value(b, nxt[-n:]), b**n)
        check(not rem and v >= 0, "outer carry")
        coeffs.append((a, max(u, 0), v, max(-u, 0)))
        y, empty = nxt, step(b, empty)
    return frames, coeffs


def cycle(b, n, h, model=None):
    """Identify the two growing bands and cross-check a complete return."""
    k = (model or spec(b)).parameter
    e, z = target(b, k, model), target(b, k+h, model)
    phases = []
    period = model.destination.period if model and model.destination else PAIRED[b][0]
    for _ in range(period):
        l, r = z[n], z[-n-1]
        mid = e[n:-n]
        check(e[:n] != e[-n:][::-1], "missing outer mismatch")
        check(z == e[:n]+(l,)*h+mid+(r,)*h+e[-n:], "nonuniform run")
        phases.append((n, (n-1).bit_length(), len(mid), (len(mid)-1).bit_length(),
                       value(b, e[:n]), l, value(b, mid), r, value(b, e[-n:])))
        e, z = step(b, e), step(b, z)
    g = (len(e)-len(target(b, k, model)))//2
    check(g > 0 and e == target(b, k+g, model) and z == target(b, k+h+g, model), "wrong return")
    return phases, g


def alternatives(b):
    if b in bands.BASES:
        return [list(bands.family(b, parity, spec(b), nums)) for parity in (0, 1)]
    return [list(widths.family(b, parity, spec(b), fixed)) for parity in (0, 1)]


def exact_width(b, d):
    if b >= 16:
        return powers.at_width(b, d, Encoding)
    if b == 13:
        return at_width_13(d % 12)
    group = alternatives(b)[d % 2]
    return group[(d//2) % len(group)]


def at_width_13(residue):
    return replace(spec(13), core=nums(intersection13.CORES[residue]))


def examples_13():
    for j in range(12):
        model = at_width_13(j)
        check(model.width % 12 == j and model.width <= 152, "wrong width residue")
        frames, _ = trace(13, model)
        phases, growth = cycle(13, 60, 6, model)
        check(growth == 3, "base 13 growth")
        # Feed one mixed tile to set the bit on entry to the middle at step 6.
        y = encode(13, "1", "0", model)
        for _ in range(6):
            y = step(13, y)
        alternate = y[66:-66]
        yield frames, phases, alternate


def source(b):
    if b == 13:
        return intersection13.source(list(examples_13()))
    model = spec(b)
    d, n, h = model.steps, len(model.prefix), model.size
    k, w, cut = model.parameter, model.width, len(model.core)//2
    name = "SetBase"+str(b)
    frames, coeffs = trace(b)

    def word(x):
        return "["+",".join(map(str, x))+"]"

    def pair(x):
        return "⟨"+",".join(map(word, x))+"⟩"

    def frame(parts):
        ends, blocks, core = parts
        return ("  ⟨"+pair(ends)+",\n    blocks "+"\n           ".join(map(pair, blocks))+
                ",\n    "+word(core)+"⟩")

    def coeff(i):
        return "⟨"+",".join(map(str, coeffs[i]))+"⟩"

    result = f"""import {"SetRuns" if b in PAIRED else "Intersection"}
import IntersectionDifference

/-!
Trajectory table for set intersection in base {b}. Tiles are indexed
by the two bits in order 00, 01, 10, 11. Each listed right half is
written most significant digit first.
-/

namespace {name}
open Intersection Coded

def blocks (a b c d : Pair {b}) (t : Bit) :=
  if t.1 then (if t.2 then d else c) else (if t.2 then b else a)

"""
    for i, row in enumerate(frames[:-1]):
        result += f"def row{i} : Row {b} :=\n"+frame(row)+"\n\n"
    tail = ",\n   ".join("("+coeff(i)+",row"+str(i+1)+")" for i in range(1, d-1))
    u, v = (0, 0) if b in PAIRED else (n-2, k-n+2)
    result += f"""def plan : Plan {b} :=
  ⟨row0,row1,{coeff(0)},
  [{tail}],
  {coeff(d-1)},{u},{v},{h}⟩

"""
    if b in PAIRED:
        ends, tiles, mid = frames[-1]
        l, r = tiles[0][0][0], tiles[0][1][0]
        phases, growth = cycle(b, n, h)
        rows = ",\n   ".join("⟨"+",".join(map(str, row))+"⟩" for row in phases[1:])
        result += f"""def cap : SetRuns.Cap {b} :=
  ⟨{pair(ends)}, {word(mid)}, {l}, {r}, {h}, {(n-1).bit_length()}, {(len(mid)-1).bit_length()}⟩

def phases : List RunCertificate.Row :=
  [{rows}]

theorem cycle : RunCertificate.chain {b} {growth} cap.first cap.first phases = true := by
  decide +kernel

theorem check : Leads plan cap.row := by decide +kernel

theorem cut : Restriction (b:={b}) (by decide) {w//2} {w-w//2} {h} :=
  Leads.restrict (left:={n}) (right:={w-n}) (h:={h}) _ check (SetRuns.safe _ cycle)
    (by decide +kernel) {cut} (by decide +kernel)
"""
    else:
        result += f"""theorem check : Sound (by decide) plan := by decide +kernel

theorem cut : Restriction (b:={b}) (by decide) {w//2} {w-w//2} {h} :=
  restrict (left:={n}) (right:={w-n}) (h:={h}) _ (j:={b.bit_length()-2}) rfl check
    (by decide +kernel) {cut} (by decide +kernel)
"""
    proof = ("Leads.diagonal" if b in PAIRED else "diagonal")
    args = ("check (SetRuns.safe _ cycle)" if b in PAIRED else f"(j:={b.bit_length()-2}) rfl check")
    return result+f"""
theorem difference : Diagonal (b:={b}) (by decide) {w//2} {w-w//2} {h} :=
  {proof} (left:={n}) (right:={w-n}) (h:={h}) _ {args}
    (by decide +kernel) {cut} (by decide +kernel) (by decide +kernel)

theorem languages :
    ¬Regular {b} (Lychrel (b:={b}) (by decide)) ∧ ¬Regular {b} (VanLandingham.Lychrel {b}) :=
  nonregular cut

#print axioms {name}.cut
#print axioms {name}.difference
#print axioms {name}.languages
end {name}
"""


def sample(b):
    tested = []
    for m in range(6):
        counts, arrivals, palindromes = Counter(), set(), set()
        for x, y in product(("".join(z) for z in product("01", repeat=m)), repeat=2):
            record = inspect(b, x, y)
            counts[record["lychrel"]] += 1
            arrivals.add(tuple(record["target"]))
            if not record["lychrel"]:
                first = step(b, encode(b, x, y))
                check(first == first[::-1] and len(first) == spec(b).width+2*m*spec(b).size,
                      "wrong palindrome")
                palindromes.add(first[:len(first)//2])
        check(counts[False] == 3**m and counts[True] == 4**m-3**m and len(arrivals) == 1,
              "restriction cardinality or common target")
        check(len(palindromes) == 2**m, "palindromic output count")
        tested.append(dict(bits=m, visited_once=counts[False], no_visit=counts[True],
                           palindromic_prefixes=len(palindromes)))
    model = spec(b)
    result = dict(base=b, prefix=display(b, model.prefix), core=display(b, model.core),
                left=[display(b, x) for x in model.high], right_inwards=[display(b, x) for x in model.low],
                initial_width=model.width, digits_per_bit=2*model.size,
                arrival=model.steps, parameter=model.parameter, checks=tested,
                one_bit=[inspect(b, x, y) for x, y in product("01", repeat=2)])
    if b == 13:
        cores = []
        for r in range(12):
            plan = at_width_13(r)
            samples = 0
            for m in range(4):
                for x, y in product(("".join(z) for z in product("01", repeat=m)), repeat=2):
                    inspect(b, x, y, plan)
                    samples += 1
            cores.append(dict(residue=r, initial_width=plan.width, core=intersection13.CORES[r],
                               samples=samples))
        result["residues"] = cores
    if b in WIDTH_BASES or b >= 16:
        if b >= 16:
            groups = [[powers.model(b, t, r, Encoding) for r in t.centres] for t in powers.TABLES]
            minimum, stride = powers.limits(Encoding)
        else:
            groups = alternatives(b)
            minimum, stride = widths.limits(groups)
        rows = []
        for group in groups:
            for plan in group:
                for x, y in product(("".join(z) for z in product("01", repeat=2)), repeat=2):
                    inspect(b, x, y, plan)
                rows.append(dict(initial_width=plan.width, stride=2*plan.size,
                                 step=plan.steps, parameter=plan.parameter,
                                 core=display(b, plan.core), samples=16))
        result["all_widths"] = dict(threshold=minimum, stride=stride, cases=rows)
    return result


def formal(folder):
    folder = folder.resolve()
    folder.mkdir(parents=True, exist_ok=True)
    k = replay.Kernels(folder)
    names = ["SetBase"+str(b) for b in SPECS]
    keys = COMMON.copy()
    for name in (*MODULES, *names, *EXTRA):
        path = folder/(name+".lean")
        shutil.copyfile(ROOT/"formal"/path.name, path)
        more = [name+".cut", name+".difference", name+".languages"] if name in names else []
        if name == "SetBase13":
            more += ["SetBase13.widths", "SetBase13.states"]
        if name == "IntersectionCarry":
            more = ["Intersection.Bridge.cross"]
        if name == "SetThirteen":
            more = ["SetThirteen.midway", "SetThirteen.trajectory", "SetThirteen.cuts"]
        if name == "IntersectionDifference":
            more = DIFFERENCE
        if name == "SetRuns":
            more = RUNS
        if name == "SetPowers":
            more = POWERS
        if name == "IntersectionMatrix":
            more = MATRIX
        if name == "IntersectionWidth":
            more = ["Intersection.AtWidth.states", "Intersection.WidePlan.width"]
        if name == "WidthRuns":
            more = ["Intersection.WideCap.width"]
        if name.startswith("WidthBase"):
            more = [name+".widths"]
        if name == "AffineWidth":
            more = ["AffineWidth.loop", "AffineWidth.Uniform.width"]
        if name == "WidthPowers":
            more = ["WidthPowers.widths"]
        if name == "WidthAll":
            more = ["Intersection.powerWidths", "Intersection.allWidths", "Intersection.allStates"]
        k.compile(name, COMMON if name == "Intersection" else more or None)
        keys.extend(more)
    (folder/"AllSets.lean").write_text("import IntersectionMatrix\nimport WidthAll\n"+"".join(
        f"import SetBase{b}\n" for b in PAIRED))
    k.compile("AllSets")
    export = folder/"AllSets.ndjson"
    with export.open("wb") as out:
        k.run("leanexport", "AllSets", "--", *keys, out=out)
    text = folder/"AllSets.txt"
    text.write_text("")
    cfg = folder/"AllSets.json"
    cfg.write_text(json.dumps(dict(export_file_path=export.name, permitted_axioms=replay.AXIOMS,
                       unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                       print_success_message=True, pp_declars=keys, pp_output_path=text.name,
                       pp_options=dict(proofs=False, width=140))))
    msg = k.run("nanoda_bin", cfg)
    ok = re.fullmatch(r"Checked (\d+) declarations with no errors", msg)
    check(ok, msg[:1000])
    statements = text.read_text()
    check(re.findall(r"^theorem ([\w.]+)", statements, re.M) == keys, "wrong declarations")
    msg = k.run("leanchecker", "--from-export", export)
    check("Lean default kernel accepts the solution" in msg, msg)
    return dict(declarations_checked=int(ok[1]), kernel_replay=["leanchecker", "nanoda_bin"],
                export_sha256=replay.digest(export), statements=statements.strip().splitlines())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--base", type=int, help="a power of two, 3, 6, 9, 11 or 13")
    ap.add_argument("--bits", nargs=2, metavar=("X", "Y"), help="two bit strings of equal length")
    ap.add_argument("--width", type=int, help="choose an encoding for this exact input width")
    ap.add_argument("--lean", action="store_true", help="compile and replay both kernels")
    ap.add_argument("--keep", type=Path, help="directory for generated kernel exports")
    ap.add_argument("--write", action="store_true", help="regenerate reports and the concrete Lean tables")
    args = ap.parse_args()
    if bool(args.bits) != bool(args.base) or args.keep and not args.lean:
        ap.error("use --base with --bits, and --keep with --lean")
    if args.width is not None and (not args.bits or args.width < 1):
        ap.error("--width requires a positive width, --base and --bits")
    if args.bits:
        if args.write or args.lean:
            ap.error("example mode and report mode are separate")
        if args.base not in SPECS and (args.base < 16 or args.base & (args.base-1)):
            ap.error("expected a power of two, 3, 6, 9, 11 or 13")
        plan = None
        if args.width is not None:
            plan = exact_width(args.base, args.width)
            if args.width != plan.width+2*plan.size*len(args.bits[0]):
                ap.error(f"this width requires {plan.width} + {2*plan.size} times the bit length")
        print(json.dumps(inspect(args.base, *args.bits, plan), indent=2))
        return
    modules = list(MODULES)
    for b in SPECS:
        name = "SetBase"+str(b)
        modules.append(name)
        f = ROOT/"formal"/(name+".lean")
        content = source(b)
        if args.write:
            f.write_text(content)
        check(f.read_text() == content, f"wrong table in {name}")
    for b in WIDTH_BASES:
        f = ROOT/"formal"/f"WidthBase{b}.lean"
        content = widths.source(b, alternatives(b), trace, cycle if b in bands.BASES else None)
        if args.write:
            f.write_text(content)
        check(f.read_text() == content, f"wrong width table in {f.name}")
    f = ROOT/"formal/WidthPowers.lean"
    content = powers.source(Encoding, trace)
    if args.write:
        f.write_text(content)
    check(f.read_text() == content, f"wrong width table in {f.name}")
    modules.extend(EXTRA)
    bases = (*SPECS, 16, 32, 64, 256, 65536)
    store(REPORT, [sample(b) for b in bases], args.write)
    print("Checked 1,365 pairs in each of", len(bases), "bases", flush=True)
    inputs = {name: replay.digest(ROOT/"formal"/(name+".lean")) for name in modules}
    if args.lean:
        with TemporaryDirectory() as tmp:
            result = formal(args.keep or Path(tmp))
        print("Replayed", result["declarations_checked"], "declarations in both kernels")
    else:
        result = json.loads(LEAN.read_bytes())["replay"]
    store(LEAN, dict(sources=inputs, replay=result), args.write and args.lean)


if __name__ == "__main__":
    main()
