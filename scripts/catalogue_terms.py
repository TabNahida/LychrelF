"""Encode the independently checked ordinary seeds for the Lean certificate checker."""
from functools import lru_cache
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import ordinary_catalog as catalog  # noqa: E402
from scripts.one_run_catalog import step  # noqa: E402


def number(base, digits):
    """Balanced assembly avoids a long chain of single-digit multiplications."""
    @lru_cache(None)
    def power(k):
        return base**k

    def read(i, n):
        if n <= 64:
            x = 0
            for a in range(i, i+n):
                x = x*base+digits[a]
            return x
        m = n//2
        return read(i, n-m)*power(m)+read(i+n-m, m)
    return read(0, len(digits))


def literal(x):
    if x.bit_length() < 256:
        return str(x)
    return '(bigHex% "' + format(x, "x") + '")'


def phase_word(base, word, w, r, s):
    l = len(word)-2*w
    catalog.check(w >= 1 and l >= 0 and word[0] and word[:w] != word[:-w-1:-1], "shell")
    fields = (w, (w-1).bit_length(), l, max(l-1, 0).bit_length(), number(base, word[:w]),
              r, number(base, word[w:-w]), s, number(base, word[-w:]))
    return "⟨" + ", ".join(map(literal, fields)) + "⟩"


def one_run(row, seed):
    b, g = row["base"], row["growth"]
    w = len(seed)//2
    digit = row["inserted_digit"]
    word = seed
    phases = []
    # Two runs of the same digit. For odd growth use two periods.
    repeat = 1+g%2
    for _ in range(row["period"]*repeat):
        catalog.check(all(x == digit for x in word[w:-w]), "one-run center")
        phases.append(phase_word(b, word, w, digit, digit))
        word = step(b, word)
        digit = (2*digit) % (b-1)
    return g*repeat//2, phases


def paired(row, seed):
    b, k = row["base"], row["entry_parameter"]
    candidates = []
    for case in catalog.read()["rows"]:
        if case["base"] != b:
            continue
        for cut in case["neutral"]:
            if (cut["bits"], cut["carries"]) != (row["schedule"], row["carries"]):
                continue
            for center in cut["centers"]:
                if center["odd"] == row["center_parity"] and "example" in center:
                    candidates.append(center["example"]["phases"])
    (words,) = candidates
    phases = []
    for x, r, m, y in words:
        s = b-1-r
        word = catalog.digits(b, x)+(r,)*k+catalog.digits(b, m)+(s,)*k+catalog.digits(b, y)
        catalog.check(phases or word == seed, "entry after the prescribed prefix")
        phases.append(phase_word(b, word, len(x), r, s))
    return row["growth"]//2, phases


def previous(row, seed):
    b = row["base"]
    records = json.loads((ROOT/"results/known_examples.json").read_bytes())["known_examples"]
    (prior,) = [r for r in records if r["base"] == b]
    phases = []
    for p in prior["pattern"]["phases"]:
        lengths, values = p["initial_lengths"], p["digits_most_first"]
        u, v = [i for i, g in enumerate(p["growth_per_cycle"]) if g]
        w = max(sum(lengths[:u]), sum(lengths[v+1:]))
        catalog.check(w <= min(sum(lengths[:u+1]), sum(lengths[v:])), "unbalanced ends")
        word = tuple(x for x, k in zip(values, lengths) for _ in range(k))
        catalog.check(phases or word == seed, "prior entrance")
        phases.append(phase_word(b, word, w, values[u], values[v]))
    return 1, phases


PREAMBLE = """import RunCertificate
import HexLiteral

open Coded RunCertificate
namespace Catalogue
set_option maxHeartbeats 0
set_option exponentiation.threshold 262144
set_option maxRecDepth 8192
"""


def theorem(row, seed):
    b = row["base"]
    entry = seed
    before = []
    for _ in range(row["entry"]):
        entry = step(b, entry)
        before.append(number(b, entry))
    method = {"one_run": one_run, "paired": paired, "prior_affine": previous}[row["proof"]]
    h, phases = method(row, entry)
    catalog.check(h > 0 and len(phases)*row["growth"] == row["period"]*2*h, "step count")
    others = ",\n  ".join(phases[1:])
    name = "base"+str(b)
    result = f"""
def start{b} : Row := {phases[0]}
def rest{b} : List Row := [
  {others}]

theorem {name} : Lychrel (b := {b}) (by decide) {literal(number(b, seed))} := by
"""
    for n in before:
        result += f"  apply prior (y := {literal(n)}) (by decide) (by decide +kernel)\n"
    result += f"""  exact checked (b:={b}) (h:={h}) (first:=start{b}) (xs:=rest{b})
    (by decide) (by decide +kernel) 0

#print axioms {name}
"""
    return result


def source(rows):
    return PREAMBLE+"".join(theorem(row, seed) for row, seed in rows)+"\nend Catalogue\n"


def batches(entries):
    """Place long rows in separate Lean modules to bound checker memory."""
    groups, size = [], []

    def cost(row):
        return row["length"]*row["period"]*(1+row["growth"]%2)

    for row in sorted(entries, key=lambda r: (-cost(r), r["base"])):
        i = next((j for j, v in enumerate(size) if v+cost(row) <= 190000), len(size))
        if i == len(size):
            groups.append([])
            size.append(0)
        groups[i].append(row["base"])
        size[i] += cost(row)
    return {f"Seeds{i:02d}": sorted(group) for i, group in enumerate(groups)}


def generate(folder):
    pairs = list(catalog.select())
    record = json.loads(catalog.REPORT.read_bytes())
    catalog.check([row for row, seed in pairs] == record["entries"], "catalogue inputs")
    data = {row["base"]: (row, seed) for row, seed in pairs}
    groups = batches(record["entries"])
    folder.mkdir(parents=True, exist_ok=True)
    for name, bases in groups.items():
        rows = [data[b] for b in bases]
        (folder/(name+".lean")).write_text(source(rows))
    return groups
