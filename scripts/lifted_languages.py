"""Decode the compact lists of useful cuts and their exact one-layer labels."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LANGUAGES = ROOT/"results/lifted_languages.json"
ROOT_ID = 1 << 13


def check(valid, why):
    if not valid:
        raise ValueError(why)


def encode(t, h, C, Z):
    return ((Z+1)<<13)+(C<<12)+(t<<6)+h


def decode(code):
    return (code>>6)&63, code&63, (code>>12)&1, (code>>13)-1


def parents(b, p, code):
    """Emit all feasible outer cuts with no unequal outgoing bits."""
    t, h, C, Z = decode(code)
    check(0 <= min(t, h) and max(t,h) < 1<<(p-1) and -1 <= Z < b, "bad cut")
    q = Z+b*C
    if not 0 <= q <= 2*b-2:
        return
    lo, hi = [None]*p, [None]*p
    a = 0
    for i in range(p-2, -1, -1):
        j = p-2-i
        T, H = (t>>j)&1, (h>>j)&1
        c = (q-H)%2
        lo[i+1], hi[i+1] = (q-H+c)//2, (q+H-c)//2
        q = lo[i+1]+b*T-c
        if not (0 <= q <= 2*b-2 and 0 <= lo[i+1] < b and 0 <= hi[i+1] < b):
            return
        a |= c<<j
    for bit in (0, 1):
        lo[0], hi[0] = Z+bit, q-Z-bit
        if not (0 <= lo[0] < b and 0 <= hi[0] < b):
            continue
        source = encode(a, t, bit, hi[0]-C)
        if source == ROOT_ID and (not C or min(hi)==0):
            continue
        yield source, tuple(lo+hi)


def expand(row):
    """The first vertex is the exterior, even if a smaller key occurs."""
    b, d, p = row["base"], row["digit"], row["period"]
    J = d*((1<<p)-1)//(b-1)
    finish = encode(J//2, J//2, J%2, d-J%2)
    states = [ROOT_ID]+[c for c in row["cuts"] if c != ROOT_ID]
    index = {code: i for i, code in enumerate(states)}
    check(len(index) == len(row["cuts"]) == len(states), "duplicate or missing exterior")
    graph = [{} for _ in states]
    for v, code in enumerate(states[1:], 1):
        for outer, label in parents(b, p, code):
            if outer in index:
                u = index[outer]
                check(label not in graph[u], "duplicate label")
                graph[u][label] = v
    return graph, index[finish]


def load(base):
    for row in json.loads(LANGUAGES.read_text())["rows"]:
        if row["base"] == base:
            return row
    raise ValueError("base absent from the lifted languages")
