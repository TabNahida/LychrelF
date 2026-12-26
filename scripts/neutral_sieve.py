"""Check the dyadic sieves for neutral and uniform four-step returns."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import lzma
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

CENTER, RIM = 28, 18
ARCHIVE = ROOT / "results/neutral_sieve.bin.xz"
REPORT = ROOT / "results/neutral_sieve.json"


def sizes(k, h):
    check(3 <= h <= k <= 29 and k >= 4, "invalid sieve exponents")
    return [(1 << (k-2))-2]+[(1 << (h+1))-2]*3


def parts(raw, k=CENTER, h=RIM):
    lengths = sizes(k, h)
    check(len(raw) == sum(lengths), "wrong length")
    i = 0
    for n in lengths:
        yield raw[i:i+n]
        i += n


def inner(data, k):
    # One bit per residue. Both lifts must be contained in the
    # previous mask and residue 26 is isolated from k=7 onward.
    prev, totals = 0b01001100, []
    for j in range(4, k+1):
        m = 1 << j
        cur = int.from_bytes(data[m//8-2:m//4-2], "little")
        parent = prev | (prev << (m//2))
        if j == 7:
            parent &= ~(1 << 26)
        check(cur & parent == cur, "inner lifts")
        totals.append([j, cur.bit_count(), parent.bit_count()-cur.bit_count()])
        prev = cur
    return prev, totals


def outside(data, h, denominator):
    # Each surviving numerator has its own bit.
    prev = bytes([{0: 1, 5: 3, 15: 15}[denominator]])
    totals = []
    for j in range(1, h+1):
        cur = data[(1 << j)-2:(2 << j)-2]
        allowed, removed = 0, 0
        for r, (x, y) in enumerate(zip(prev+prev, cur, strict=True)):
            if not denominator:
                if j < 3:
                    check(y == 1, "short neutral mask")
                elif (r % 8 != 3 and r % 4 != 2) or (j >= 7 and r % 128 == 26):
                    x = 0
            check(x & y == y, "exterior lifts")
            allowed += y != 0
            removed += (x-y).bit_count()
        totals.append([j, allowed, removed])
        prev = cur
    return prev, totals


def repeat(mask, n):
    raw = bytearray(len(mask)//8)
    for j, value in enumerate(mask):
        if value:
            raw[j//8] |= 1 << (j % 8)
    return int.from_bytes(raw*n, "little")


def combine(center, rims, k, h):
    """Count b modulo 225*2^k, using the two coordinates of the CRT."""
    neutral, fifths, fifteenths = rims
    check(all(len(x) == 1 << h for x in rims), "unequal moduli")
    copies = 1 << (k-h)
    # For each dyadic coordinate, b=1 mod 25 accounts for nine
    # odd coordinates. If none survived, b=1 mod 225 can add one.
    only = bytes(y and not x for x, y in zip(fifths, fifteenths, strict=True))
    n = center & repeat(neutral, copies)
    a = repeat(fifths, copies)
    b = repeat(only, copies)
    check(a & b == 0, "overlap in uniform count")
    count = 225*n.bit_count()
    uniform = 9*a.bit_count()+b.bit_count()
    overlap = 9*(a & n).bit_count()+(b & n).bit_count()
    total = count+uniform-overlap
    modulus = 225 << k
    return dict(neutral_residues=n.bit_count(), neutral=count, uniform=uniform,
                intersection=overlap, union=total, modulus=modulus,
                upper_density=str(Fraction(total, modulus)))


def analyze(data, k=CENTER, h=RIM):
    center, *ext = parts(data, k, h)
    first, ct = inner(center, k)
    tables, rims = [ct], []
    for d, v in zip((0, 5, 15), ext, strict=True):
        allowed, stats = outside(v, h, d)
        tables.append(stats)
        rims.append(allowed)
    return combine(first, rims, k, h), tables


def results(data, outputs, k=CENTER, h=RIM):
    totals, tables = analyze(data, k, h)
    records = {}
    for name, rows, log in zip(("center", "neutral", "fifths", "fifteenths"),
                               tables, outputs, strict=True):
        seen = [list(map(int, x.split())) for x in log.splitlines()]
        for row, (power, removed, vertices) in zip(rows, seen, strict=True):
            check([row[0], row[2]] == [power, removed] and vertices >= removed, "audit count")
            row.append(vertices)
        records[name] = rows
    return dict(minimum_base=100002, center_exponent=k, exterior_exponent=h,
                raw_sha256=sha256(data).hexdigest(), **totals,
                columns=["exponent", "residues_left", "classes_rechecked", "cuts_rechecked"],
                sieves=records)


def generate(folder, k=CENTER, h=RIM):
    binary = folder/"neutral_sieve"
    return b"".join(subprocess.check_output([binary, *args]) for args in (
        [str(k)], [str(h), "0"], [str(h), "5"], [str(h), "15"]))


def audit(folder, data, k=CENTER, h=RIM):
    binary = folder/"audit_neutral_sieve"
    logs = [subprocess.check_output([binary, *args], input=part).decode()
            for part, args in zip(parts(data, k, h), ([], ["0"], ["5"], ["15"]), strict=True)]
    return results(data, logs, k, h)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--generate", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--counts", action="store_true", help="Python-only recount, skips graph replay")
    args = ap.parse_args()
    if (args.write and not args.generate) or (args.counts and args.generate):
        ap.error("--write requires --generate and --counts precludes it")
    data = generate(args.bin_dir) if args.generate else lzma.decompress(ARCHIVE.read_bytes())
    if args.counts:
        import json
        saved = json.loads(REPORT.read_text())
        check(saved["raw_sha256"] == sha256(data).hexdigest(), "sieve digest")
        counts, tables = analyze(data)
        check(all(saved[k] == v for k, v in counts.items()), "CRT counts")
        for rows, expected in zip(tables, saved["sieves"].values(), strict=True):
            check(rows == [x[:3] for x in expected], "lift counts")
        print(counts)
        return
    report = audit(args.bin_dir, data)
    if args.write:
        with TemporaryDirectory(dir=ARCHIVE.parent) as temp:
            path = Path(temp)/ARCHIVE.name
            path.write_bytes(lzma.compress(data))
            check(lzma.decompress(path.read_bytes()) == data, "compression")
            path.replace(ARCHIVE)
    else:
        check(data == lzma.decompress(ARCHIVE.read_bytes()), "different sieve")
    store(REPORT, report, args.write)
    print("Checked upper density", report["upper_density"])


if __name__ == "__main__":
    main()
