"""Turn a decimal price tree into bounded Lean kernel computations.

The packed data and the subdivision are untrusted proof inputs. The exported
theorem uses the same bank in the edge check and in the bound for 196.
"""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import lzma
import shutil

from scripts.return_seeds import check, store

ROOT = Path(__file__).resolve().parents[1]
CODES = ROOT / "results/decimal_trade.xz"
LEAN = ROOT / "results/decimal_trade_lean.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits", "MiddleFlat",
    "MiddleGrowth", "MiddleDefect", "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
    "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep", "GuardReference", "GuardTime",
    "GuardFirst", "GuardCopy", "CopyColumns", "GaugeColumns", "HexLiteral", "TradeCheck",
    "TradeLocal", "TradeValue", "TradeBounds",
)
FINAL = ("TradeAt196", "DecimalTrade")
KEYS = tuple("DecimalTrade."+key for key in (
    "oneStep", "telescope", "combined", "bothSharp", "otherSharp", "prefix196", "for196",
    "certified", "credit196", "prefixBalance", "universal", "decimal196", "later196",
))
DEPTH = 14
CAP = 4500
BLOCK = 64
PAIRS = [(i, a) for i in range(1, 19) for a in (0, 1)]


def decode(raw):
    """Merge identical subtrees. The root has no child for a zero sum."""
    stream = iter(raw)
    index = {}
    rows = [()]*6
    maxima = list(range(6))
    counts = [1]*6

    def node(level):
        v = next(stream, None)
        check(v is not None and (v == 255 or (v < 6 and level)), "invalid tree")
        if v < 6:
            return v
        check(level < DEPTH, "tree too deep")
        children = tuple(node(level+1) for _ in range(int(not level), 19))
        if children not in index:
            index[children] = len(rows)
            maxima.append(max(maxima[i] for i in children))
            counts.append(sum(counts[i] for i in children))
            rows.append(children)
        return index[children]

    check(node(0) == len(rows)-1 and next(stream, None) is None, "trailing data")
    check(len(rows[-1]) == 18, "no root")
    rows[-1] = (0, *rows[-1])
    return rows, maxima, counts


def bank_file(rows, maxima):
    def code(i):
        return i if i < 6 else (i-5)*8+maxima[i]

    check(code(len(rows)-1) < 1 << 19, "cursor overflow")
    # Nineteen 19-bit child codes per row. The code's last three bits
    # are its price bound. The first packed row is unused.
    packed = [0] + [sum(code(t) << (19*j) for j, t in enumerate(row)) for row in rows[6:]]

    def term(k, n):
        if n == 1:
            v = sum(d << (361*j) for j, d in enumerate(packed[k*BLOCK:(k+1)*BLOCK]))
            return f'(Bank.row (bigHex% "{v:x}"))'
        w = n//2
        return f"(Bank.fork {(k+w)*BLOCK}\n{term(k, w)}\n{term(k+w, n-w)})"

    return f"""import TradeCheck
import HexLiteral
namespace DecimalTrade
set_option maxRecDepth 16384
set_option maxHeartbeats 700000000
def bank : Bank := {term(0, (len(packed)+BLOCK-1)//BLOCK)}
def root : Nat := {code(len(rows)-1)}
end DecimalTrade
"""


def module(q, a):
    return f"TradeBranch{q:02}H{a}"


def portion(rows, counts, q, a):
    """Each declaration is small enough for a direct kernel reduction."""
    blocks = []

    def descend(i, n, h, name):
        if counts[i] <= CAP:
            blocks.append(f"theorem done{name} : verify bank {n} P{name}=true := by decide +kernel")
            return
        subs = []
        for z in range(19):
            r, x = divmod(19*h+z, 2)
            child = f"{name}_{z}"
            blocks.append(f"def P{child} : Point := step bank P{name} {z}")
            descend(rows[i][r], n-1, x, child)
            subs.append("done"+child)
        blocks.append(f"""theorem done{name} : verify bank {n} P{name}=true :=
  combine bank {n-1} P{name} (by decide +kernel) (by decide +kernel)
    """+" ".join(subs))

    name = f"{q}a{a}"
    blocks.append(f"def P{name} : Point := start bank root {q} {a}")
    descend(rows[-1][q], 13, a, name)
    blocks.append(f"""theorem first{name} : good bank root {q} {a}=true := by
  change (decide (P{name}.x%8 ≤ 5) && verify bank 13 P{name})=true
  rw [Bool.and_eq_true]
  exact ⟨by decide +kernel,done{name}⟩""")
    return """import TradeCore

namespace DecimalTrade
set_option maxHeartbeats 1000000000
set_option maxRecDepth 16384

"""+"\n\n".join(blocks)+"\n\nend DecimalTrade\n"


def finish():
    imports = "\n".join("import "+module(q, a) for q, a in PAIRS)
    cases = [f"first{q}a{a}" for q, a in reversed(PAIRS)]
    entries = ["⟨"+b+","+a+"⟩" for a, b in zip(cases[::2], cases[1::2])]
    return imports+"""

namespace DecimalTrade
set_option maxHeartbeats 1500000
theorem certified : accepts bank root=true := by
  simp only [accepts, every, Bool.and_eq_true]
  exact ⟨"""+",\n    ".join(entries)+""", True.intro⟩
end DecimalTrade
"""


def generate(folder=None):
    rows, maxima, counts = decode(lzma.decompress(CODES.read_bytes()))
    sources = {"TradeCore": bank_file(rows, maxima)}
    sources.update((module(q, a), portion(rows, counts, q, a)) for q, a in PAIRS)
    sources["TradeVerified"] = finish()
    if folder is not None:
        for k, v in sources.items():
            (folder / (k+".lean")).write_text(v, encoding="utf-8")
    return sources, sorted(PAIRS, key=lambda pair: -counts[rows[-1][pair[0]]])


def split_compile(k, jobs, order):
    def build(pair):
        name = module(*pair)
        k.run("lean", "-o", name+".olean", name+".lean")
        print(name, flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(build, order))
    k.run("lean", "-o", "TradeVerified.olean", "TradeVerified.lean")



def check_export(k, write):
    """Pin the hand-written sources, generated sources and checked proof terms."""
    from scripts import proof_replay as pr
    sources, _ = generate()
    files = {m: ROOT/"formal"/(m+".lean") for m in MODULES+FINAL}
    for name, path in files.items():
        check((k.folder/path.name).read_bytes() == path.read_bytes(), "changed source "+name)
    for name, text in sources.items():
        check((k.folder/(name+".lean")).read_text(encoding="utf-8") == text, "generated "+name)
    data = pr.verify_export(k, FINAL[-1], list(KEYS))
    data["inputs"] = {"formal/"+path.name: pr.replay.digest(path) for path in files.values()}
    data["tree_sha256"] = sha256(lzma.decompress(CODES.read_bytes())).hexdigest()
    data["generated"] = {m+".lean": sha256(s.encode()).hexdigest() for m, s in sources.items()}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def replay(folder, jobs, write):
    from scripts import proof_replay as pr
    check(jobs >= 1, "need at least one job")
    k = pr.replay.Kernels(folder)
    k.env["LEAN_NUM_THREADS"] = "1"
    for name in MODULES+FINAL:
        path = folder/(name+".lean")
        shutil.copyfile(ROOT/"formal"/path.name, path)
    _, order = generate(folder)
    for name in MODULES+("TradeCore",):
        k.compile(name)
    split_compile(k, jobs, order)
    for name in FINAL:
        k.compile(name)
    check_export(k, write)
