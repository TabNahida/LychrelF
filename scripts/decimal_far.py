"""Verify saved decimal 196 endpoints. Supply a full transcript for a long replay."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_ancestry as parents, decimal_orbit as orbit  # noqa: E402
from scripts.return_seeds import check  # noqa: E402

REPORT = ROOT/"results/decimal_far.json"

# Two unbounded integers, with a byte for each column sum. A carry
# started by a value >=10 propagates through an entire run of nines.
GENERATE = bytes(int(i >= 10) for i in range(256))
NINE = bytes(255*int(i == 9) for i in range(256))


def digits(q, gen, nine, ones, order):
    g = int.from_bytes(gen, order)
    p = int.from_bytes(nine, order)
    incoming = ((p+(g << 8)) ^ p) & ones
    outgoing = g | (incoming & p)
    value = int.from_bytes(q, order) + incoming - 10*outgoing
    return value.to_bytes(len(q), order), outgoing >> (8*(len(q)-1))


def extend(q, horizon=1_000_000):
    """Keep exactly the outer columns fixed for both possible carries."""
    q = bytes(q)
    check(q and q[0] and max(q) <= 18 and horizon >= 1, "bad extension")
    depth = len(q)
    ones = int.from_bytes(b"\1"*depth, "little")
    passed = most = 0
    while passed < horizon:
        j = len(q.rstrip(b"\x09"))-1
        if j < 0:
            break
        gen, nine = q.translate(GENERATE), q.translate(NINE)
        lo, _ = digits(q, gen, nine, ones, "little")
        hi, e = digits(q, gen, nine, ones, "big")
        fixed = j+e
        if e:
            hi = b"\1"+hi
        a, b = int.from_bytes(lo[:fixed], "little"), int.from_bytes(hi[:fixed], "little")
        diff = a ^ b
        if not diff:
            break
        most = max(most, ((diff & -diff).bit_length()-1)//8)
        ones >>= 8*(len(q)-fixed)
        q = (a+b).to_bytes(fixed, "little")
        passed += 1
    return dict(initial_pairs=depth, steps=passed, final_pairs=len(q), max_agreement=most)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--transcript", type=Path)
    p.add_argument("--ancestry", action="store_true", help="compare C++ and Python counts")
    args = p.parse_args()
    data = json.loads(REPORT.read_text())
    for item in data["endpoints"]:
        source = item["orbit"]
        q = [int(c, 19) for row in source["sums"] for c in row]
        check(sum(source["first_mismatch"]) == source["steps"]+1, "histogram")
        check(extend(q) == source["continuation"], "continuation")
        check(orbit.fixed_prefix(q, source["continuation"]["steps"]) == source["continuation"],
              "decimal continuation")
    if not args.transcript:
        if args.ancestry:
            p.error("--ancestry requires --transcript")
        print("Checked both stored 512-pair prefixes and histograms.")
        return
    text = args.transcript.read_text()
    n = len(text.partition("\n")[0])-len("growth ")
    row = next((v for v in data["endpoints"] if v["orbit"]["steps"] == n), None)
    check(row is not None, "expected 50 or 100 million steps")
    check(orbit.report(text, n, extension=row["orbit"]["continuation"]["steps"]) == row["orbit"],
          "transcript differs")
    word = text.splitlines()[-1][5:]
    if "extended" in row:
        check(extend(orbit.prefix(word, 65536)) == row["extended"], "extended endpoint")
    if args.ancestry:
        counts, = parents.native([word])
        check([parents.identify(c) for c in counts] == row["parent_counts"], "count fingerprints")
        check(tuple(map(parents.integer, counts)) == tuple(parents.literal(word)), "count mismatch")
    print("Verified the transcript for", n, "steps.")


if __name__ == "__main__":
    main()
