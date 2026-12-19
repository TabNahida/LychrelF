#!/usr/bin/env python3
"""Check entire useful graphs in the prime-period single-overflow census."""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.lifted_languages import LANGUAGES, ROOT_ID, check, decode, expand
from scripts.verify_period_three import growth
from scripts.verify_one_overflow_congruence import layer
from scripts.verify_one_overflow_ends import last_pairs

SOURCE = ROOT/"scripts/lifted_useful_cuts.cpp"
CENSUS = ROOT/"results/lifted_one_overflow.json"
OLD = ROOT/"results/period_three_languages.json"
SOURCES = [SOURCE, ROOT/"scripts/lifted_one_overflow.cpp", ROOT/"scripts/audit_lifted_one_overflow.cpp"]


def inputs():
    for s in json.loads(CENSUS.read_text())["witnesses"]:
        p, n = len(s["schedule"]), s["base"]-1
        B = 2**p-1
        yield (p, n//(B*B), B*s["digit"]//n), s


def read(stream):
    data = {}
    for line in stream.splitlines():
        p, k, j, front, back, count, *ids = map(int, line.split())
        check((p,k,j) not in data and min(front,back) >= count and len(ids) == count,
              "vertex count")
        check(ids == sorted(set(ids)) and ROOT_ID in ids, "cut list")
        data[p,k,j] = (front, back, ids)
    return data


def compare_old(old, graph, end):
    """Label-preserving isomorphism with the unrestricted 001 graph."""
    check(len(graph) == old["vertices"], "overlap vertices")
    past = [{} for _ in graph]
    for u, v, *a in old["arcs"]:
        past[u][tuple(a)] = v
    mapping, queue = {0:0}, [0]
    for u in queue:
        r = mapping[u]
        check((u == end) == (str(r) in old["ends"]) and graph[u].keys() == past[r].keys(),
              "overlap labels")
        for label, v in graph[u].items():
            if v not in mapping:
                mapping[v] = past[r][label]
                queue.append(v)
            check(mapping[v] == past[r][label], "overlap edge")
    check(len(set(mapping.values())) == len(graph), "overlap bijection")


def audit(row, seed, old):
    graph, end = expand(row)
    p, b, d = row["period"], row["base"], row["digit"]
    check((p, b, d) == (len(seed["schedule"]), seed["base"], seed["digit"]), "seed metadata")
    identifiers = [ROOT_ID]+[a for a in row["cuts"] if a != ROOT_ID]
    incoming = defaultdict(list)
    depth, queue = {0:0}, [0]
    for u in queue:
        labels = set()
        a, r, c, z = decode(identifiers[u])
        for label, v in graph[u].items():
            x, y = label[:p], label[p:]
            check(0 <= min(label) <= max(label) < b and (u or min(y)>0), "digits")
            check((x[0],y[0]) not in labels, "indistinguishable choices")
            labels.add((x[0], y[0]))
            t, h, C, Z = decode(identifiers[v])
            sums = [l+w for l,w in zip(x, y)]
            for i in range(p-1):
                j = p-2-i
                check(divmod(sums[i]+((a>>j)&1), b) == ((t>>j)&1, x[i+1]), "low")
                check(divmod(sums[i]+((h>>j)&1), b) == ((r>>j)&1, y[i+1]), "high")
            f = y[0]-z
            check(divmod(sums[-1]+c,b) == (C,x[0]) and sums[-1]-b*f == Z, "overflow")
            check(f in (0,1) and (u or f==1), "overflow bit")
            layer(b-1, p, (a,r,c,z), (t,h,C,Z), f, sums)
            incoming[v].append((u,label))
            if v not in depth:
                depth[v] = depth[u]+1
                queue.append(v)
    check(len(queue) == len(graph) and depth[end] == seed["width"], "reached vertices")
    stable = tuple(2**i*d % (b-1) for i in range(p))
    check(graph[end].get(stable*2) == end, "padding loop")
    for u, final in incoming[end]:
        if u != end:
            for _, previous in incoming[u]:
                last_pairs(b, d, previous, final)
    equal = []
    for i in range(p):
        queue, seen = [0], {0}
        for u in queue:
            for lab,v in graph[u].items():
                if lab[i] == lab[i+p] and v not in seen:
                    queue.append(v)
                    seen.add(v)
        check(end not in seen, "palindromic phase")
        equal.append(len(queue))
    if b in old:
        compare_old(old[b], graph, end)
    return dict(width=depth[end], vertices=len(graph), edges=sum(map(len, graph)),
                matching_only=equal, **growth(graph,end))


def summary(rows):
    answer = {}
    for p in (3,5,7):
        part = [s for s in rows if s["period"]==p]
        classes = Counter(s["kind"] for s in part)
        degrees = Counter(str(s["degree"]) for s in part if s["kind"] == "polynomial")
        answer[str(p)] = dict(bases=len(part), vertices=sum(s["vertices"] for s in part),
                              edges=sum(s["edges"] for s in part), categories=classes,
                              degrees=degrees, finite_orbits=sum(s.get("count",0) for s in part))
    return answer


def bindings():
    return {s.name:sha256(s.read_bytes()).hexdigest() for s in [*SOURCES,CENSUS,OLD]}


def merge(primary, independent):
    left, right = read(primary), read(independent)
    old = {r["base"]: r for r in json.loads(OLD.read_text())}
    rows = []
    for key, seed in inputs():
        a,b,ids = left.pop(key)
        x,y,other = right.pop(key)
        check(ids == other, "different useful cuts")
        row = dict(period=key[0], base=seed["base"], digit=seed["digit"],
                   processed=[a,b,x,y], cuts=ids)
        row.update(audit(row, seed, old))
        rows.append(row)
    check(not left and not right, "extra target")
    return dict(sources=bindings(), summary=summary(rows), rows=rows)


def verify(data):
    check(data["sources"] == bindings(), "changed input")
    old = {r["base"]: r for r in json.loads(OLD.read_text())}
    for row, (_,seed) in zip(data["rows"], inputs(), strict=True):
        check(row["cuts"] == sorted(set(row["cuts"])) and min(row["processed"]) >= row["vertices"],
              "record")
        for k,v in audit(row,seed,old).items():
            check(row[k] == v, "classification")
    check(summary(data["rows"]) == data["summary"], "summary")


def run(threads):
    jobs = [" ".join(map(str,t))+"\n" for t,_ in inputs()]
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp)/"languages"
        subprocess.run(["g++","-std=c++20","-O3","-Wall","-Wextra","-march=native",
                        SOURCE,"-o",target],check=True)
        with ThreadPoolExecutor(max_workers=threads) as pool:
            def work(task):
                mode, text = task
                return subprocess.check_output([target,mode],input=text,text=True)
            chunks = ["".join(jobs[i::threads]) for i in range(threads)]
            return merge(*("".join(pool.map(work,[(m,q) for q in chunks]))
                           for m in ("lift","audit")))


def save(data):
    LANGUAGES.write_text(json.dumps(data,separators=(",",":"))+"\n")
    print(data["summary"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads",type=int,default=4)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    if args.check:
        report = json.loads(LANGUAGES.read_text())
        verify(report)
        print(report["summary"])
    else:
        save(run(args.threads))
