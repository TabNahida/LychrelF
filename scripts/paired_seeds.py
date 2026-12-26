"""Reconstruct paired words, check their polynomial identities, and replay Lean.

Digit lines are decimal lists in most-significant-first order. The optional
search obtains finite paths from C++. No search or path data are needed for
the verification of the resulting words.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import lzma
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402
from scripts import catalogue_terms as ct, verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import check, fingerprint, step, store  # noqa: E402

CENSUS = ROOT / "results/paired_short.json"
REPORT = ROOT / "results/paired_seeds.json"
DIGITS = ROOT / "results/paired_digits.txt.xz"
LEAN = ROOT / "results/paired_lean.json"
# Positive examples outside the three exhaustive surveys.
EXTRA = [(20, "00010001", "01001011", 0, 91, 13),
         (77, "001001", "001001", 0, 4, 26),
         (2993, "0000100001", "0010100101", 0, 152, 12)]


def targets():
    hits = json.loads(CENSUS.read_bytes())["neutral_returns"]
    return sorted(EXTRA + [tuple(t) for t in hits])


def pair(b, pattern, old, new):
    """Given consecutive cuts, solve the affine temporal circuit for q0."""
    eq = []
    slope, bias, den = 1, 0, 1
    for mode, (a, d), (A, D) in zip(pattern, old, new, strict=True):
        h = b if mode == "H" else 1
        l = b if mode == "L" else 1
        bias = (l+h)*bias+den*((d-b*D)*h+(b*a-A)*l)
        slope *= l+h
        den *= l*h
        eq.append((b*a-A, h, d-b*D, l))
    q, r = divmod(-bias, slope-den)
    check(r == 0, "fixed sum")
    first = q
    for t, h, s, l in eq:
        y, r = divmod(q+t, h)
        x, w = divmod(q+s, l)
        check(r == w == 0 and 0 <= y < b and 0 <= x < b, "digits")
        q = x+y
    check(q == first, "time closure")
    return y, x


def decode(records, target):
    b, bits, c, odd, w, rad = target
    p = len(bits)
    check(next(records).split() == [str(b), bits, c, str(w), str(odd), str(rad)], "path")
    outer = next(records).split()
    path = next(records).split()
    check(outer[0] == "O" and path[0] == "P", "path protocol")
    out = tuple(map(int, outer[1:]))
    vals = list(map(int, path[1:]))
    check(len(out) == 2*w and len(vals) == 2*(rad+1)*p, "length")
    pat = paired.modes(bits, odd)
    tab = [tuple(zip(vals[i:i+2*p:2], vals[i+1:i+2*p:2]))
           for i in range(0, len(vals), 2*p)]
    check(tab[0] == paired.neutral(b, pat, c) and paired.cap(b, pat, tab[-1]), "middle")
    pairs = [pair(b, pat, x, y) for x, y in zip(tab, tab[1:])]
    z = ()
    if odd:
        i = pat.index("H")
        val, scale = 0, 1
        while True:
            a, d = tab[-1][i]
            val = 2*val+a*scale+d
            if pat[i] != "O":
                scale = b+1-scale
            i = (i+1) % p
            if not i:
                break
        z = (val,)
    return out[::2]+tuple(a for a, _ in pairs)+z+tuple(d for _, d in pairs[::-1])+out[::-2]


def insert(word, w, a, b, k):
    return word[:w]+(a,)*k+word[w:-w]+(b-1-a,)*k+word[-w:]


def polynomial(b, u, w, a):
    """Integer coefficients of (b-1)*value in ascending powers of z=b**k."""
    m = b-1
    v = b**w
    x, c, y = ct.number(b, u[:w]), ct.number(b, u[w:-w]), ct.number(b, u[-w:])
    t = b**(len(u)-2*w)
    return m*y-(m-a)*v, (m*c+m-a-a*t)*v, (m*x+a)*t*v


def phases(target, seed):
    b, bits, c, odd, w, rad = target
    h = bits.count("1")//2
    check(h and bits.count("1") == 2*h and len(c) == len(bits) and set(c+bits) <= {"0", "1"},
          "invalid schedule")
    check(w >= 1 and odd in (0, 1) and len(seed) == 2*(w+rad)+odd, "width")
    check(b >= 3 and all(0 <= n < b for n in seed), "seed digits")
    rows = []
    u = seed
    for j, r in enumerate(bits):
        a = (b-1)*int(c[j-1])
        check(u[0] and u[:w] != u[:-w-1:-1], "missing fixed mismatch")
        rows.append((u, a))
        y = step(b, u)
        check(len(y) == len(u)+int(r), "growth")
        u = y
    check(u == insert(seed, w, rows[0][1], b, h), "period")
    return rows


def certify(target, seed):
    b, bits, c, odd, w, rad = target
    rows = phases(target, seed)
    h = bits.count("1")//2
    coefs = [polynomial(b, u, w, a) for u, a in rows]
    mismatch = []
    for j, (u, a) in enumerate(rows):
        mismatch.append(next(i for i in range(w) if u[i] != u[-1-i]))
        back = polynomial(b, u[::-1], w, b-1-a)
        nxt = coefs[(j+1) % len(rows)]
        shift = b**h if j+1 == len(rows) else 1
        check(all(coefs[j][i]+back[i] == nxt[i]*shift**i for i in range(3)), "polynomial")
    return dict(base=b, period=len(bits), growth=2*h, schedule=bits, carries=c, parity=odd,
                width=w, radius=rad, length=len(seed), seed_sha256=fingerprint(seed),
                mismatch=mismatch)


def generate(binary, jobs):
    request = "".join(f"W {b} {bits} {c} {odd}\n" for b, bits, c, odd, _, _ in jobs)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "paths"
        with path.open("w") as out:
            subprocess.run([binary], input=request, text=True, stdout=out, check=True)
        with path.open() as lines:
            for job in jobs:
                yield decode(lines, job)
            check(not lines.readline(), "extra path")


def read():
    with lzma.open(DIGITS, "rt") as inp:
        for line in inp:
            yield tuple(map(int, line.strip().split(",")))


def survey(jobs, seeds, dest=None):
    index = []
    digest = sha256()
    for i, (job, seed) in enumerate(zip(jobs, seeds, strict=True), 1):
        row = certify(job, seed)
        index.append(dict(line=i, **row))
        line = (",".join(map(str, seed))+"\n").encode()
        digest.update(line)
        if dest:
            dest.write(line)
    bases = {r["base"] for r in index}
    return dict(digit_lines_sha256=digest.hexdigest(), bases=len(bases),
                odd_bases=sum(b % 2 for b in bases), digits=sum(r["length"] for r in index),
                entries=index)


def theorem(job, seed):
    b, bits, _, _, w, _ = job
    rows = phases(job, seed)
    values = [ct.phase_word(b, y, w, a, b-1-a) for y, a in rows]
    others = ",\n  ".join(values[1:])
    return f"""
def start{b} : Row := {values[0]}
def rest{b} : List Row := [
  {others}]

theorem base{b} : Lychrel (b := {b}) (by decide) {ct.literal(ct.number(b, seed))} := by
  exact checked (b:={b}) (h:={bits.count("1")//2}) (first:=start{b}) (xs:=rest{b})
    (by decide) (by decide +kernel) 0

#print axioms base{b}
"""


def modules(jobs, seeds, data):
    """Avoid repeating large files in Git. All sources are regenerated."""
    examples = {20, 77, 295, 2993}
    table, entries = {}, []
    for job, seed, row in zip(jobs, seeds, data["entries"], strict=True):
        check(job[0] == row["base"] and fingerprint(seed) == row["seed_sha256"], "input")
        b = job[0]
        if b not in table:
            table[b] = job, seed, row
            if b not in examples:
                entries.append(row)
    batches = {"PairedExamples": sorted(examples)}
    for key, group in ct.batches(entries).items():
        batches["Paired"+key] = group
    for name, bases in batches.items():
        terms = "".join(theorem(*table[b][:2]) for b in bases)
        text = ct.PREAMBLE+terms+"\nend Catalogue\n"
        yield name, text, [table[b][2] for b in bases]


def formal(folder, jobs, data):
    folder.mkdir(parents=True, exist_ok=True)
    kernels = replay.Kernels(folder)
    kernels.common()
    records = {}
    for name, text, rows in modules(jobs, read(), data):
        if name == "PairedExamples":
            check((ROOT / "formal/PairedExamples.lean").read_text() == text, "example source")
        (folder / (name+".lean")).write_text(text)
        kernels.export(name, [r["base"] for r in rows])
        records[name] = replay.replay(kernels, name, rows, controls=name == "PairedExamples")
    return record(records)


def record(records):
    return dict(inputs={"formal/"+m+".lean": replay.digest(ROOT / "formal" / (m+".lean"))
                        for m in replay.MODULES},
                digit_index_sha256=replay.digest(REPORT), modules=records)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true", help="reconstruct full paths in C++")
    ap.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    ap.add_argument("--write", action="store_true", help="replace regenerated reports")
    ap.add_argument("--lean", action="store_true", help="build and check one proof per base")
    ap.add_argument("--keep", type=Path, help="folder for generated Lean files and exports")
    ap.add_argument("--base", type=int, help="extract digit lines for a single base")
    args = ap.parse_args()
    if args.keep and not args.lean:
        ap.error("--keep needs --lean")
    if args.write and not (args.search or args.lean):
        ap.error("--write needs --search or --lean")
    jobs = targets()
    if args.base is not None:
        if args.search or args.lean or args.write:
            ap.error("--base is an extraction command only")
        rows = json.loads(REPORT.read_bytes())["entries"]
        seen = False
        for job, seed, row in zip(jobs, read(), rows, strict=True):
            if job[0] == args.base:
                check(dict(line=row["line"], **certify(job, seed)) == row, "digit file")
                print(",".join(map(str, seed)))
                seen = True
        check(seen, "no paired seed in this supplement")
        return
    seeds = generate(args.bin_dir / "paired_short", jobs) if args.search else read()
    if args.search and args.write:
        with TemporaryDirectory(dir=REPORT.parent) as tmp:
            path = Path(tmp)/DIGITS.name
            with lzma.open(path, "wb") as out:
                data = survey(jobs, seeds, out)
            path.replace(DIGITS)
    else:
        data = survey(jobs, seeds)
    store(REPORT, data, args.write and args.search)
    print("Checked", len(jobs), "returns in", data["bases"], "bases", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, formal(args.keep or Path(tmp), jobs, data), args.write)


if __name__ == "__main__":
    main()
