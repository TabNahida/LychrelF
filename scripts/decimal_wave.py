"""A 228-step transfer for arbitrarily long decimal sum prefixes.

C++ uses packed lanes. Python recomputes each uncertain output by two
ordinary integer additions and checks the complete set at each join.
"""
from __future__ import annotations

import argparse
import json
import re
from dataclasses import dataclass
from hashlib import sha256
from math import prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_refine as refine  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ENGINE = refine.ENGINE.with_name("decimal_wave")
REPORT = ROOT/"results/decimal_wave.json"
ALPHABET = "0123456789ABCDEFGHI"
CAP, START, PERIOD = 6144, 53, 64
ROWS = """\
8C9AA97974BBBGA25DA7639EFGB9BBA48A347B9BF79EDC78767AA54A96BB78FI1BFEHH804BBB8154D9FE9A942B6B39C47B9BGFH88EAC94886BCEA
H50219FIE9344E15B71FC799CE404419H078F304BG9985FGECF11B909E33FHBH43CAGFH09343H2A970CA019952E28949F304ECFHH92599GGD36A1
8D523B5FE4D7896679879AH92894485B787FE9346969IDBDC897231AA4869EAAC7648DE89C77BA30H73411AIE777AHDE5934989EG7C7F96EB7972
H6B472CB9A6FGICCEIGF91F95GI88GB2FGFB9978CID9H8485HIE463119GD99225FC8H79I94FF3171EF68231I9FEF1G89BI68IH99DG4GA9E93FIE4
8E86B955217CDGC68EGD5B75FCGHGF948DD819HFBCD48GCCDDHE9A942B6B39C47B9BGFH88EAC94886BCEA54A96BB78FI1BFEHH804BBB8154D9FE9
H8HD29BA42F58E5DH9E7C2FBB6EGEB99H77H39FC4679HD6688GA019952E28949F304ECFHH92599GGD36A1B909E33FHBH43CAGFH09343H2A970CA0
8GGC6C13568BDDA9C85CA58848BCC7208FEFBD597ADH7CACEGF811AIE777AHDE5934989EG7C7F96EB797231AA4869EAAC7648DE89C77BA30H7341
HDE5E436ACH388205HB51BGG8H365F40HBAC47BIF18FG526AEBH231I9FEF1G89BI68IH99DG4GA9E93FIE463119GD99225FC8H79I94FF3171EF682""".split()
# One entry for each starting depth 73..104. The phase advances by
# four for every further 32 pairs. The second number is a time.
ENTRY = (
    (4, 98), (5, 105), (3, 115), (3, 123), (6, 128), (0, 134), (3, 139), (2, 148),
    (3, 155), (1, 157), (1, 165), (7, 175), (1, 181), (3, 187), (5, 193), (7, 199),
    (6, 208), (7, 223), (5, 233), (5, 241), (0, 246), (2, 252), (5, 257), (4, 266),
    (5, 273), (3, 275), (3, 283), (7, 287), (3, 291), (5, 297), (3, 307), (5, 313),
)
INTERFACE = ("6A", "73", "74", "77", "78", "7B")
LEFT = bytes(48+min(x, 9) for x in range(19))+bytes(237)
RIGHT = bytes(48+max(0, x-9) for x in range(19))+bytes(237)
UNBIAS = bytes(96)+bytes(range(160))


def decode(text):
    return bytes(ALPHABET.index(c) for c in text)


def encode(q):
    return "".join(ALPHABET[x] for x in q)


def row(phase, length):
    w = ROWS[phase % 8]
    return decode((w[:START]+w[START:]*(length//PERIOD+1))[:length])


def streams():
    """Check the infinite column equations by two full spatial periods."""
    check(len(ROWS) == 8 and all(len(w) == START+PERIOD for w in ROWS), "period dimensions")
    # Match the packed constants checked by Lean, including both carries.
    code = (ROOT/"formal/WaveColumns.lean").read_text()
    packed = re.findall(r"^  \| (\d|_) => 0x([0-9a-f]+)$", code, re.M)
    check([i for i, _ in packed] == list("0123456_"), "Lean phase keys")
    costs = (ROOT/"formal/WaveBound.lean").read_text().split("def entry (")[0]
    check([(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", costs)] == list(ENTRY),
          "Lean entry table")
    end = START+2*PERIOD
    for p in range(8):
        q = row(p, end+PERIOD)
        check(q[0] in (8, 17) and any(z % 2 for z in q[:12]), "outside digits")
        lo = [0]
        for z in q:
            lo.append((lo[-1]+z)//10)
        check(lo[START] == lo[START+PERIOD], "low carry period")
        hi = [0]*(len(q)+1)
        for j in range(len(q)-1, -1, -1):
            hi[j] = (q[j]+hi[j+1])//10
        check(any(z != 9 for z in q[end:]) and hi[START] == hi[START+PERIOD],
              "high carry period")
        constants = sum((q[i]+32*lo[i]+64*hi[i]) << (7*i) for i in range(START+PERIOD))
        check(constants == int(packed[p][1], 16), "Lean column data")
        e = p % 2
        check(hi[0] == e, "growth")
        nxt = row(p+1, end)
        for i in range(end):
            x = (q[i]+lo[i]) % 10
            y = 1 if i < e else (q[i-e]+hi[i-e+1]) % 10
            check(x+y == nxt[i], "next phase")
            if i == 0:
                check((y, x) == ((1, 7) if e else (9, 8)), "outer mismatch")
        # At any cut m >= 57 the last reset is inside the periodic
        # region. Moving the cut by 32 pairs and time by four phases
        # preserves its local inputs, including the incoming low carry.
        other = row(p+4, end)
        check(other[START+32:end] == q[START:end-32], "diagonal shift")
        check(any(z != 9 for z in q[START:57]), "reset")
        carry = 0
        for z in other[:START+32]:
            carry = (z+carry)//10
        check(carry == lo[START], "low carry shift")


def split_count(q):
    check(q and q[0] > 0 and max(q) <= 18, "illegal outside word")
    return (min(q[0]+1, 19-q[0])-int(q[0] <= 9))*prod(min(x+1, 19-x) for x in q[1:])


@dataclass(frozen=True)
class Segment:
    phase: int
    depth: int
    steps: int
    choices: tuple[str, ...] = ()


def entry(d):
    check(d >= 73, "need at least 73 disjoint pairs")
    r, j = divmod(d-73, 32)
    p, t = ENTRY[j]
    return Segment((p+4*r) % 8, d, t), r


def native(s):
    header = " ".join(map(str, (s.phase, s.depth, s.steps, len(s.choices))))
    data = "\n".join([*ROWS, header, *s.choices])+"\n"
    out = subprocess.check_output([ENGINE], input=data, text=True).splitlines()
    m, length, size, work, layers = map(int, out[0].split())
    tails = {decode(z) for z in out[1:]}
    check(len(out) == 1+size == 1+len(tails) and 1 <= size <= CAP and
          all(len(w) == length for w in tails), "malformed frontier")
    return m, tails, work, layers


def alternatives(z, low, e):
    """Two independent base-ten blocks for the last reset and everything inward."""
    n = len(z)-e
    if not n:
        return b"", b""
    a, b = z.translate(LEFT), z.translate(RIGHT)
    high = int(a)+int(b)
    units = int(a[::-1])+int(b[::-1])+low
    base = 10**n
    # A gain suppresses the first low and the last high digit in this
    # block. High digits before the reset are already determined.
    fixed = str(units//10**e % base).zfill(n)[::-1].encode()
    v = int.from_bytes(fixed, "big")

    def result(bit):
        other = str((high+bit)//10**e % base).zfill(n).encode()
        return (int.from_bytes(other, "big")+v).to_bytes(n, "big").translate(UNBIAS)
    return result(0), result(1)


def replay(s):
    """Replay the whole set. Shortening must preserve every projected prefix."""
    m = s.depth
    tails = {decode(z) for z in s.choices} if s.choices else {b""}
    work = layers = 0
    for t in range(s.steps):
        p = (s.phase+t) % 8
        q, e = row(p, m+12), p % 2
        size = len(next(iter(tails)))
        check(q[m:m+size] in tails, "lost predicted trajectory")
        work += len(tails)
        layers += size
        j = m-1
        while j >= 0 and q[j] == 9:
            j -= 1
        check(j >= 0, "missing reset")
        low = 0
        for a in q[:j]:
            low = (a+low)//10
        change = j+e
        outputs = set()
        for tail in tails:
            outputs.update(alternatives(q[j:m]+tail, low, e))
        predicted = row(p+1, m)[change:m]
        while predicted and any(not z.startswith(predicted) for z in outputs):
            predicted = predicted[:-1]
        m = change+len(predicted)
        check(m > 0, "unprotected output")
        for length in range(min(12, len(next(iter(outputs)))-len(predicted)), -1, -1):
            tails = {z[len(predicted):len(predicted)+length] for z in outputs}
            if len(tails) <= CAP:
                break
    return m, tails, work, layers


def join(phase, m, tails):
    check(phase % 8 == 6 and m >= 57, "wrong entry into transfer")
    out = set()
    for w in tails:
        v = row(phase, m)[57:m]+w
        check(len(v) >= 2 and encode(v[:2]) in INTERFACE, "illegal transfer word")
        out.add(encode(v[:2]))
    return sorted(out)

def inspect(segment, project=True, literal=True):
    m, tails, work, layers = native(segment)
    if literal:
        check((m, tails, work, layers) == replay(segment), "different set in decimal replay")
    report = dict(depth=segment.depth, phase=segment.phase, steps=segment.steps, kept=m,
                  alternatives=len(tails), total_states=work, total_widths=layers,
                  sha256=sha256(b"\n".join(sorted(tails))).hexdigest())
    if project:
        report["interface"] = join(segment.phase+segment.steps, m, tails)
    return report


def proof(literal=True):
    streams()
    check(len(ENTRY) == 32 and row(6, 59)[-2:] == decode("77") and "77" in INTERFACE,
          "interface misses reference")
    arrival = [inspect(entry(d)[0], literal=literal) for d in range(73, 105)]
    cycle = inspect(Segment(2, 89, 228, INTERFACE), literal=literal)
    end = inspect(Segment(6, 57, 348, INTERFACE), project=False, literal=literal)
    check(tuple(cycle["interface"]) == INTERFACE, "transfer does not close exactly")
    check(max(57*r["depth"]//8-r["steps"] for r in arrival) == 429, "uniform loss")
    return dict(rows=ROWS, depth_step=32, phase_step=4, period=228, interface=INTERFACE,
                limit=CAP, entries=arrival, transfer=cycle, terminal=end)

PROOF = ROOT/"results/decimal_wave_lean.json"
MODULES = (refine.MODULES[:refine.MODULES.index("RefineGraph")+1]
           + ("WaveColumns", "WaveStep", "WaveLift", "WaveBound", "WaveExamples"))
KEYS = ["DecimalRead.Wave."+s for s in (
    "uniform", "checked", "head", "good", "shifts", "not_finite", "columns", "mismatch",
    "advance", "Step.more", "Join.more", "Segment.run", "Passes.sound", "entry_cost",
    "terminal", "recur", "initial", "seven", "realization", "bounded", "example200")]


def kernel(folder, write):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, KEYS)
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)

def terminal(z, literal=True):
    word = row(6, 57)+decode(z)
    data = refine.run(word, 381, 16384, 4)
    if literal:
        check(data == refine.replay(word, 381, 16384, 4), "terminal graph disagreement")
    return terminal_summary(z, data)


def terminal_summary(z, data):
    check(z in INTERFACE and data and len(data[0]) == 381 and len(data) <= 4, "bad terminal")
    summaries = [refine.summary(a) for a in data]
    check(not summaries[-1]["live"] and not summaries[-1]["marks"], "terminal still open")
    return dict(word=z, steps=381, budget=16384, passes=summaries)


def example(phase, d, steps):
    """Take the largest possible high digit in each split and an empty middle."""
    sums = row(phase, d)
    start = (sums.translate(LEFT)+sums[::-1].translate(RIGHT)).decode("ascii")
    x = start
    check(x[0] != "0" and x != x[::-1], "invalid first term")
    for i in range(steps):
        y = str(int(x)+int(x[::-1]))
        check(y != y[::-1], "palindromic example")
        if i < steps-33:
            e = (phase+i) % 2
            check(len(y)-len(x) == e and y[0]+y[-1] == ("17" if e else "98"), "outside pair")
        x = y
    return dict(depth=d, phase=phase, through=steps, alternating=steps-33, sums=encode(sums),
                outside_splits=str(split_count(sums)), example=start)


def extras(literal=True):
    # For all eight phases at d=200, transfer after starting at
    # 104+3*32 pairs. A shift by 12 phases toggles the two half-periods.
    blocks, examples = [], []
    for p in range(8):
        a = (p+4) % 8
        t = 313-(p-1) % 8
        if p != 1:
            blocks.append(inspect(Segment(a, 104, t), literal=literal))
        else:
            check(ENTRY[-1] == (a, t), "main example")
        examples.append(example(p, 200, t+3*228+381))
    check(len({v["sums"] for v in examples}) == 8, "repeated outside word")
    return dict(entries=blocks, examples=examples,
                combined=str(sum(int(x["outside_splits"]) for x in examples)))


def report(literal=True):
    data = proof(literal)
    data["all_phases_at_200"] = extras(literal)
    data["terminal_graphs"] = [terminal(z, literal) for z in INTERFACE]
    return data


def verify_part(k):
    """Replay one independently checkable part of the stored numerical proof."""
    data = json.loads(REPORT.read_text())
    if 0 <= k < 32:
        actual = inspect(entry(73+k)[0])
        reference = data["entries"][k]
    elif k == 32:
        actual = inspect(Segment(2, 89, 228, INTERFACE))
        reference = data["transfer"]
    elif k == 33:
        actual = inspect(Segment(6, 57, 348, INTERFACE), project=False)
        reference = data["terminal"]
    elif 34 <= k < 41:
        p = (0, 2, 3, 4, 5, 6, 7)[k-34]
        actual = inspect(Segment((p+4) % 8, 104, 313-(p-1) % 8))
        reference = data["all_phases_at_200"]["entries"][k-34]
    elif 41 <= k < 47:
        actual = terminal(INTERFACE[k-41])
        reference = data["terminal_graphs"][k-41]
    else:
        raise ValueError("part must lie in 0..46")
    check(reference == actual, "replay disagrees with report")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="repeat the C++ checks independently in Python")
    parser.add_argument("--part", type=int, help="independently replay one numerical part (0..46)")
    parser.add_argument("--depth", type=int, help="print the prescribed sums and time for this depth")
    parser.add_argument("--lean", action="store_true", help="check the column equations and lifting theorem")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    check(not args.write or args.verify or args.lean, "writing requires --verify or --lean")
    streams()
    if args.part is not None:
        check(args.depth is None and not args.write and not args.verify and not args.lean,
              "--part runs alone")
        verify_part(args.part)
        print("Replayed part", args.part)
        return
    if args.depth is not None:
        s, r = entry(args.depth)
        print("Phase", s.phase, "through step", s.steps+228*r+381)
        print(encode(row(s.phase, args.depth)))
    if args.lean:
        with TemporaryDirectory() as loc:
            kernel(Path(loc), args.write)
    if args.verify or (not args.lean and args.depth is None):
        data = report(args.verify)
        store(REPORT, data, args.write)
        print("Verified 32 entries, the 228-step transfer and all six terminal graphs.")


if __name__ == "__main__":
    main()
