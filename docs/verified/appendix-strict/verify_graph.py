#!/usr/bin/env python3
"""Recreate the invariant, invert every local equation, and check each descent."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
CPP = ROOT/"decimal_graph.cpp"
DIGITS = range(10)
BITS = (0, 1)


def check(cond, what):
    if not cond:
        raise ValueError(what)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def reverse_column(inner):
    # Start with the delayed high digit, working backwards in time.
    def earlier(j, t):
        if j < 0:
            yield t, 0
            return
        C = inner >> (2*j) & 1
        H = inner >> (2*j+1) & 1
        for h in BITS:
            q, c = divmod(t + 10*(C+h) - H, 2)
            if q+c-10*C in DIGITS and q+H-10*h in DIGITS and 0 <= q <= 18:
                for a, w in earlier(j-1, q):
                    yield a, w | (c+2*h) << (2*j)

    W, C = inner >> 7, inner >> 6 & 1
    for h in BITS:
        q = W+10*h-1
        if not 0 <= q <= 18:
            continue
        for c in BITS:
            x = q+c-10*C
            if x in DIGITS:
                for a, w in earlier(2, q):
                    for y in DIGITS:
                        yield a, x+y, w+64*c+128*(y+1-h)


def central(d):
    digits = [d]
    for _ in range(4):
        digits.append(2*digits[-1] % 9)
    carry = [int(x >= 5) for x in digits[:-1]]
    return (sum(3*c*4**j for j, c in enumerate(carry[:3])) + 64*carry[-1]
            + 128*(digits[-1]+1-carry[-1]))


def parse(data):
    anchor, *rows = [list(map(int, r.split())) for r in data.splitlines()]
    v = len(rows)
    check(len(anchor) == 3 and v < 1024, "graph size")
    tags, edges = [], []
    for i, row in enumerate(rows):
        check(row[0] == i and len(row) >= 22, "row index")
        tag = row[1:20]
        check(all(0 <= t < v or 1024 <= t < 4096 for t in tag), "tag")
        arcs = list(zip(row[20::2], row[21::2], strict=True))
        check(len(set(arcs)) == len(arcs) and
              all(0 <= c < 1408 and 0 <= b < v for c, b in arcs), "arcs")
        tags.append(tag)
        edges.append(set(arcs))
    return anchor, tags, edges


def validate(inverses, anchor, tags, edges):
    for a, d, b in zip(anchor, (1, 7, 4), anchor[1:]+anchor[:1], strict=True):
        check((central(d), b) in edges[a], "missing triangle")
    exterior = []
    totals = Counter()
    for a, links in enumerate(edges):
        for i, b in links:
            if i in (128, 1279):
                exterior.append([a, i, b])
                check(all(j != i for j, _ in edges[b]), "adjacent exterior labels")
            for x, y, c in inverses[i]:
                s, t = tags[a][x], tags[b][y]
                totals["tested"] += 1
                if s < 1024 and t < 1024:
                    check((c, t) in edges[s], "missing projected edge")
                    totals["live"] += 1
                if s >= 1024 and s % 2 == 0:
                    check(1024 <= t < s and t % 2 == 0, "no right descent")
                    totals["right_descent"] += 1
                if t >= 1024 and t % 2 == 1:
                    check(1024 <= s < t and s % 2 == 1, "no left descent")
                    totals["left_descent"] += 1
    return dict(totals, vertices=len(edges), edges=sum(map(len, edges)),
                triangle=anchor, triangle_labels=[central(d) for d in (1, 7, 4)],
                isolated_exterior=sorted(exterior))


def steps(inverses, start, digits, height):
    # Independent directed deletion by indegrees and outdegrees. Use tuples
    # of actual sums as coordinates, avoiding any dependence on integer width.
    g = [((j,), (j+1 if j+1 < len(digits) else 0,), central(d)) for j, d in enumerate(digits)]
    for depth in range(1, height+1):
        ext = [(a+(x,), b+(y,), c) for a, b, i in g for x, y, c in inverses[i]]
        enters, leaves = defaultdict(list), defaultdict(list)
        for j, (a, b, _) in enumerate(ext):
            leaves[a].append(j)
            enters[b].append(j)
        vertices = set(enters) | set(leaves)
        indeg = {v: len(enters[v]) for v in vertices}
        outdeg = {v: len(leaves[v]) for v in vertices}
        queue = [v for v in vertices if not indeg[v] or not outdeg[v]]
        dead = set(queue)
        for v in queue:
            for j in leaves[v]:
                u = ext[j][1]
                indeg[u] -= 1
                if not indeg[u] and u not in dead:
                    dead.add(u)
                    queue.append(u)
            for j in enters[v]:
                u = ext[j][0]
                outdeg[u] -= 1
                if not outdeg[u] and u not in dead:
                    dead.add(u)
                    queue.append(u)
        g = [(a, b, c) for a, b, c in ext if a not in dead and b not in dead]
        yield [start, depth, len(ext), len(g), len(vertices)-len(dead),
               sum(c == 128 for a, b, c in g), len(dead)]


def generate(raw):
    anchors, *lines = [list(map(int, r.split())) for r in raw.splitlines()]
    check(anchors == [172,237,720] and len(lines) == 746, "chart size")
    out = ["""import DecimalGraph

/-! Generated by the C++ graph search and the Python serializer.
The kernel separately checks the complete invariant. -/
namespace FourPhase.Graph.Chart

def digit (c b : Nat) : Arc :=
  ⟨⟨c%2,c/2%2,c/4%2,c/8%2,c/16%2,c/32%2,c/64%2,c/128⟩,b⟩

def missing : Book := .leaf empty
"""]
    for k,row in enumerate(lines):
        i,*tail=row
        check(i==k and max(tail[:19])<4096 and len(tail)%2==1, "row")
        packed=sum(q<<(12*j) for j,q in enumerate(tail[:19]))
        arcs=",".join(f"digit {c} {v}" for c,v in zip(tail[19::2],tail[20::2],strict=True))
        out.append(f"def row{i} : Book := .leaf ⟨{packed},[{arcs}]⟩\n")
    def node(i, step):
        if step==1024:
            return f"row{i}" if i<len(lines) else "missing"
        a=node(i,step*2)
        b=node(i+step,step*2)
        spec=f"(.fork {a} {b})"
        if step in (1,2,4,8,16,32,64,128,256):
            name=f"part{step}_{i}" if step>1 else "book"
            out.append(f"def {name} : Book := {spec}\n")
            return name
        return spec
    node(0,1)
    out.append("\nend FourPhase.Graph.Chart\n")
    return "".join(out)


def split(n):
    out=["""import DecimalChart

/-! Split the finite computation into small lemmas to bound peak memory.
    Each leaf is evaluated by the kernel, with no external decision oracle. -/
namespace FourPhase.Graph.Chart
set_option maxRecDepth 48000
set_option maxHeartbeats 64000000

theorem merge {g a b : Book} (x : allOK g a = true) (y : allOK g b = true) :
    allOK g (.fork a b) = true := Bool.and_eq_true_iff.mpr ⟨x,y⟩
"""]
    for i in range(n):
        out.append(f"theorem block{i} : allOK book part{n}_{i} = true := by decide +kernel\n")
    def link(i,step):
        if step==n:
            return "block"+str(i)
        return "(merge "+link(i,step*2)+" "+link(i+step,step*2)+")"
    out.append("\ntheorem certified : Valid book :=\n  "+link(0,1)+"\n\n")
    out.append("#print axioms FourPhase.Graph.Chart.certified\nend FourPhase.Graph.Chart\n")
    return "".join(out)


def verify(tmp):
    expected = {}
    for compiler, flags in (("g++", ["-O3"]), ("clang++", ["-O2", "-fsanitize=undefined",
                                                              "-fno-sanitize-recover=all"])):
        exe = tmp/"engine"
        subprocess.run([compiler, "-std=c++20", "-Wall", "-Wextra", *flags, CPP, "-o", exe],
                       check=True, timeout=180)
        runs = {mode: subprocess.check_output([exe]+([mode] if mode else []), timeout=180)
                for mode in ("", "--counts", "--table")}
        check(not expected or expected == runs, "different compilers")
        expected = runs
        print("Generated graph with", compiler, flush=True)
    for key, file in (("", "certificate.txt"), ("--counts", "counts.txt")):
        check(expected[key] == (ROOT/file).read_bytes(), file)
    inverses = [list(reverse_column(i)) for i in range(1408)]
    data = Counter(tuple(map(int, x.split())) for x in expected["--table"].splitlines())
    check(data == Counter((i, *item) for i, lst in enumerate(inverses) for item in lst),
          "local transition multiset")
    print("Inverted", data.total(), "local transitions", flush=True)
    records = [list(map(int, x.split())) for x in expected["--counts"].splitlines()]
    check(records == [r for seq in ((3,), (6,), (1, 7, 4), (2, 5, 8))
                      for r in steps(inverses, seq[0], seq, 4 if len(seq) == 1 else 13)],
          "layer counts")
    raw = expected[""].decode()
    anchor, tags, edges = parse(raw)
    res = validate(inverses, anchor, tags, edges)
    print("Checked graph", res, flush=True)
    check(generate(raw).encode() == (ROOT/"DecimalChart.lean").read_bytes(), "chart")
    check(split(64).encode() == (ROOT/"DecimalBound.lean").read_bytes(), "bound")
    print("Reproduced both generated Lean modules", flush=True)
    controls = []

    def reject(what, *args):
        try:
            validate(inverses, *args)
        except ValueError as err:
            check(str(err) == what, str(err))
            controls.append(what)
        else:
            raise ValueError("missed "+what)

    damaged = [s.copy() for s in edges]
    damaged[anchor[0]].remove((central(1), anchor[1]))
    reject("missing triangle", anchor, tags, damaged)
    damaged = [s.copy() for s in edges]
    damaged[0].add((128, 0))
    reject("adjacent exterior labels", anchor, tags, damaged)
    wrong = [r.copy() for r in tags]
    # Replace the image of the middle point with an impossible descent.
    wrong[anchor[0]][2] = 1024
    reject("no right descent", anchor, wrong, edges)
    sources = [Path(__file__), CPP, *(ROOT/name for name in
                                   ("certificate.txt", "counts.txt", "DecimalChart.lean", "DecimalBound.lean"))]
    print("Rejected mutations", controls, flush=True)
    return dict(res, damaged_rejected=controls, local_transitions=data.total(), layers=len(records),
                transfer_sha256=sha256(expected["--table"]).hexdigest(),
                files={p.name: digest(p) for p in sources})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        report = json.dumps(verify(Path(tmp)), indent=2, sort_keys=True)+"\n"
    path = ROOT/"graph.json"
    if args.write:
        path.write_text(report)
    check(path.read_text() == report, "different report")
    print("Complete graph certificate verified.")
