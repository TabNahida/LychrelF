#!/usr/bin/env python3
"""Encode a finite binary string as an ordinary Lychrel orbit at growth one."""
import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.lifted_languages import LANGUAGES, check, expand, load
from scripts.one_run_catalog import Family


def shortest(graph, source, end):
    """Return the labelled edges of a shortest route or None."""
    queue, parent = [source], {source: None}
    for u in queue:
        if u == end:
            path = []
            while u != source:
                a, lab = parent[u]
                path.append((a, u, lab))
                u = a
            return tuple(reversed(path))
        for lab,v in graph[u].items():
            if v not in parent:
                parent[v] = (u, lab)
                queue.append(v)
    return None


def distances(edges, source):
    depth, queue = {source: 0}, [source]
    for u in queue:
        for v in edges[u]:
            if v not in depth:
                depth[v] = depth[u]+1
                queue.append(v)
    return depth


@dataclass(frozen=True)
class OrbitCode:
    base: int
    period: int
    digit: int
    entry: tuple
    loops: tuple
    exit: tuple

    def path(self, code):
        if not isinstance(code, str) or set(code)-set("01"):
            raise ValueError("use a finite string of zeros and ones")
        block = tuple(edge for bit in code for edge in self.loops[int(bit)])
        return self.entry+block+self.exit

    def family(self, code, short=True):
        path = self.path(code)
        word = tuple(e[2][self.period] for e in path) + tuple(e[2][0] for e in path[::-1])
        f = Family(self.base, "0"*(self.period-1)+"1", self.digit, word)
        return f.shortened() if short else f


def constructor(row):
    """Choose two different first returns at the same branching vertex."""
    graph, end = expand(row)
    prev = [[] for _ in graph]
    for u, edges in enumerate(graph):
        for dest in edges.values():
            prev[dest].append(u)
    left = distances([list(x.values()) for x in graph],0)
    right = distances(prev,end)
    candidates = [u for u,row_edges in enumerate(graph) if len(row_edges)>1]
    for u in sorted(candidates, key=lambda a:(a==end, left[a]+right[a],a)):
        turns = []
        for lab,v in sorted(graph[u].items(), key=lambda item:(item[1],item[0])):
            tail = shortest(graph,v,u)
            if tail is not None:
                turns.append(((u,v,lab),)+tail)
        if len(turns)<2:
            continue
        entry = shortest(graph,0,u)
        suffix = shortest(graph,u,end)
        if u==end:
            suffix = next(t for t in turns if len(t)>1)
        check(suffix[-1][0]!=end, "trailing padding")
        return OrbitCode(row["base"],row["period"],row["digit"],entry,tuple(turns[:2]),suffix)
    raise ValueError("no exponential language for this base in the search")


def generate(base, code, k=0, *, short=True):
    return constructor(load(base)).family(code, short).word(k)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", nargs="?", type=int, help="omit to list the exponential cases")
    parser.add_argument("code", nargs="?", default="")
    parser.add_argument("-k", type=int, default=0, help="initial run length")
    parser.add_argument("--phase-zero", action="store_true", help="use the untrimmed first phase")
    args = parser.parse_args()
    if args.base is None:
        print("base period")
        for row in json.loads(LANGUAGES.read_text())["rows"]:
            if row["kind"] == "exponential":
                print(row["base"], row["period"])
    else:
        try:
            print(json.dumps(generate(args.base, args.code, args.k, short=not args.phase_zero)))
        except ValueError as e:
            parser.error(str(e))
