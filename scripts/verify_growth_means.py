#!/usr/bin/env python3
"""Check integer growth certificates by adding the two complete exterior blocks."""
import argparse
from array import array
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryFile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402

REPORT = ROOT/"results/growth_means.json"
CASES = ((2, 24), (3, 4), (4, 2), (5, 6), (6, 7), (9, 6), (10, 4), (11, 5), (12, 3), (14, 4))


def check(ok, message):
    if not ok:
        raise ValueError(message)


def read_int(stream):
    return struct.unpack("=i", stream.read(4))[0]


def read_vector(stream, kind, length=None):
    n = read_int(stream)
    check(0 < n <= 16_000_000 and (length is None or length == n), "array length")
    data = array(kind)
    check(data.itemsize == (4 if kind == "i" else 8), "integer format")
    data.fromfile(stream, n)
    return data


def layer(b, scale, prior, ranks):
    low, high, edges, delta = array("Q"), array("Q"), array("i"), bytearray()
    radix = 2*b-1
    if prior is not None:
        old_l, old_h, old_edges, old_delta = prior
    count = 1 if prior is None else len(old_l)
    index = array("i", [-1])*len(ranks)
    tried = 0
    for i in range(count):
        left = old_l[i] if prior is not None else 0
        right = old_h[i]*b if prior is not None else 0
        for q in range(int(prior is None), radix):
            u = i*radix+q-int(prior is None)
            L, H = left+scale*q, right+q
            x = L//scale % b
            start = len(edges)
            for h in (0, 1):
                # The sum from the leading block either has the same
                # width, or has one extra digit and drops its low digit.
                S = H+h
                growth = S >= scale*b
                y = (S//b if growth else S) % b
                edges.append(-1)
                delta.append(growth)
                if prior is None:
                    v = x+y-1
                else:
                    old = 2*i+(q+h)//b
                    j = old_edges[old]
                    if j == -1:
                        continue
                    check(old_delta[old] == growth, "projected overflow")
                    v = j*radix+x+y
                tried += 1
                check(0 <= v < len(ranks) and ranks[v] <= ranks[u], "topological rank")
                if ranks[v] == ranks[u]:
                    edges[-1] = v
            if edges[start] == edges[start+1] == -1:
                del edges[start:]
                del delta[start:]
            else:
                index[u] = len(low)
                low.append(L)
                high.append(H)
    for k, v in enumerate(edges):
        if v != -1:
            check(index[v] != -1, "missing equal-rank vertex")
            edges[k] = index[v]
    stats = dict(candidates=len(ranks), candidate_edges=tried, vertices=len(low),
                 edges=len(edges)-edges.count(-1))
    return (low, high, edges, delta), stats


def bound(stream, graph, sign):
    low, high, edges, delta = graph
    p, q = read_int(stream), read_int(stream)
    check(0 <= p <= q and q > 0, "mean range")
    potential = read_vector(stream, "q", len(low))
    cycle = read_vector(stream, "i")
    for key, j in enumerate(edges):
        if j >= 0:
            check(potential[j]-potential[key//2] >= sign*(q*delta[key]-p), "potential inequality")
    check(all(0 <= k < len(edges) for k in cycle), "witness range")
    check(all(edges[k] == cycle[(t+1) % len(cycle)]//2 for t, k in enumerate(cycle)), "open witness")
    check(q*sum(delta[k] for k in cycle) == p*len(cycle), "witness mean")
    return dict(mean=str(Fraction(p, q)), potential_span=max(potential)-min(potential),
                length=len(cycle), carries="".join(str(k % 2) for k in cycle),
                overflow="".join(str(delta[k]) for k in cycle),
                start_blocks=[low[cycle[0]//2], high[cycle[0]//2]])


def verify(stream, b, depth):
    check([read_int(stream) for _ in range(3)] == [0x4c594746, b, depth], "certificate header")
    levels, graph, scale = [], None, 1
    for _ in range(depth):
        length = (2*b-1)*len(graph[0]) if graph else 2*b-2
        graph, counts = layer(b, scale, graph, read_vector(stream, "i", length))
        levels.append(counts)
        scale *= b
    lower = bound(stream, graph, -1)
    upper = bound(stream, graph, 1)
    check(not stream.read(1), "unexpected data")
    return dict(base=b, depth=depth, lower=lower, upper=upper, layers=levels)


def replay(binary, case, keep=None, read=None):
    b, depth = case
    name = f"{b}-{depth}.bin"
    if read is not None:
        with (read/name).open("rb") as f:
            return verify(f, b, depth)
    with ((keep/name).open("w+b") if keep else TemporaryFile()) as f:
        subprocess.run([binary, str(b), str(depth)], check=True, stdout=f)
        f.seek(0)
        return verify(f, b, depth)


def reproduce(bin_dir=None, keep=None, read=None):
    rows = []
    if keep:
        keep.mkdir(exist_ok=True, parents=True)

    def inspect(binary):
        for case in CASES:
            row = replay(binary, case, keep, read)
            print(*case, row["lower"]["mean"], row["upper"]["mean"], row["layers"][-1], flush=True)
            rows.append(row)

    if read:
        inspect(None)
    else:
        with executable("growth_means", bin_dir=bin_dir) as binary:
            inspect(binary)
    return dict(scope="Bounds on all asymptotic length growth, sharp on the indicated local graphs",
                rows=rows, sources={p.name: sha256(p.read_bytes()).hexdigest() for p in
                                    (Path(__file__), ROOT/"scripts/growth_means.cpp")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--write", action="store_true")
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--keep", type=Path, help="keep native-endian binary certificates")
    options.add_argument("--read", type=Path, help="check existing certificates without C++")
    args = parser.parse_args()
    result = json.dumps(reproduce(args.bin_dir, args.keep, args.read), indent=2, sort_keys=True)+"\n"
    if args.write:
        REPORT.write_text(result)
    else:
        check(result == REPORT.read_text(), "saved growth report differs")
    print("Verified cycle means")
