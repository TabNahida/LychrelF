#!/usr/bin/env python3
"""Audit the lifted one-overflow congruence on labelled edges and literal columns."""
from collections import Counter, defaultdict
import json
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.one_run_catalog import catalogue

REPORT = ROOT / "results/one_overflow_congruence.json"
OUTSIDE = (0, 0, 0, 0)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def pack(bits):
    v = 0
    for digit in bits:
        require(digit in (0, 1), "nonbit")
        v = 2*v + digit
    return v


def layer(n, p, outer, inner, f, sums):
    """Check the exact laws, also when B does not divide n."""
    L = 1 << (p-1)
    B = 2*L-1
    t, h, C, Z = inner
    a, r, c, z = outer
    U, u, e = Z+C, z+c, f-C
    require(0 <= t < L and 0 <= h < L and -1 <= Z <= n, "cut range")
    require(sums[-1] == U+n*f+e and sums[0] == U+u+(n+2)*e, "overflow")
    require(L*sums[0] == sums[-1]-a-h+(n+1)*(t+r), "ordinary block")
    F, F0 = L*U+t-h, L*u+a-r
    G, G0 = L*F-B*h, L*F0-B*r
    R, defect = f-L*e+t+r, L*e+r-t
    require(F0-F == -B*(U+e)+n*R, "first law")
    require(G0-G == -B*(F+defect)+L*n*R, "second law")
    require(F % gcd(n, B) == 0, "first congruence")
    if n % B == 0:
        require(t == r and f == C, "exceptional carry")
        require(G % gcd(n, B*B) == 0, "second congruence")
        if n % (B*B) == 0:
            k = n//(B*B)
            A, rem = divmod(F-2*B*h, B*B)
            V, low = divmod(A-h, L)
            require(rem == 0 and low == t, "integer coordinates")
            require(U == B*B*V+4*L*h+4*(L-1)*t, "offset congruence")
            require(F0-2*B*r == B*B*(k*(2*t+C)-(L-1)*V-h-t), "inverse coordinate")
    return defect


def terminal(n, p, digit, cut, total=0):
    B, L = (1 << p)-1, 1 << (p-1)
    J, rem = divmod(B*digit, n)
    require(not rem and 0 < J < B, "invalid numerator")
    require(cut == (J//2, J//2, J%2, digit-J%2), "terminal")
    M = gcd(B, n)
    require((L*L*digit-B*(J//2+total)) % gcd(n, B*M) == 0, "terminal correction")
    if M == B:
        require(total == 0, "unexpected correction")
    if n % (B*B) == 0:
        require((J*(n//(B*B))-4*(J//2)) % B == 0, "lifted residue")
    return J


def graph(data):
    """Recover cuts solely from directed digit labels, including loop edges."""
    b = data["base"]
    by_source = defaultdict(list)
    for u, v, *label in data["arcs"]:
        by_source[u].append((v, label))
    cuts, queue = {0: OUTSIDE}, [0]
    edges, neutral = 0, [0]*3
    for u in queue:
        a, r, c, z = cuts[u]
        for v, word in by_source[u]:
            require(len(word) == 6 and all(0 <= x < b for x in word), "label")
            require(u or min(word[3:]) > 0, "noncanonical")
            q = [word[i]+word[i+3] for i in range(3)]
            t = h = 0
            for i in range(2):
                C, x = divmod(q[i]+((a >> (1-i)) & 1), b)
                H = word[4+i]+b*((r >> (1-i)) & 1)-q[i]
                require(x == word[i+1] and H in (0, 1), "ordinary digit")
                t, h = 2*t+C, 2*h+H
            f = word[3]-z
            C, x = divmod(q[-1]+c, b)
            require(x == word[0] and f in (0, 1) and (u or f == 1), "overflow digit")
            inner = (t, h, C, q[-1]-b*f)
            if v not in cuts:
                queue.append(v)
                cuts[v] = inner
            require(cuts[v] == inner, "edge inconsistency")
            layer(b-1, 3, cuts[u], inner, f, q)
            for i, s in enumerate(q):
                neutral[i] += s == b-1
            edges += 1
    require(len(queue) == data["vertices"] and len(data["arcs"]) == edges, "graph coverage")
    (end, d), = data["ends"].items()
    J = terminal(b-1, 3, d, cuts[int(end)])
    return J, neutral


def literal(family):
    """Read all carries by adding a word and its reverse from right to left."""
    b, w = family.base, family.width
    p = len(family.schedule)
    require(family.schedule == "0"*(p-1)+"1", "rotation")
    words = list(family.phases(2))
    carries = []
    for i, word in enumerate(words):
        cs = [0]
        for x, y in zip(word, reversed(word)):
            cs.append((x+y+cs[-1])//b)
        require(cs[-1] == int(i == p-1), "length")
        carries.append(cs)
    outer, total, count = OUTSIDE, 0, 0
    for j in range(w):
        q = [word[j]+word[-1-j] for word in words]
        low = pack(cs[j+1] for cs in carries[:-1])
        high = pack(cs[-j-2] for cs in carries[:-1])
        f = carries[-1][-j-1]
        inner = (low, high, carries[-1][j+1], q[-1]-b*f)
        defect = layer(b-1, p, outer, inner, f, q)
        total += defect
        count += defect != 0
        outer = inner
    J = terminal(b-1, p, family.digit, outer, total)
    return dict(base=b, period=p, numerator=J, layers=w, exceptional=count,
                correction_sum=total, full_modulus=(b-1) % (2**p-1) == 0)


def verify():
    counts, neutral, vertices, edges = Counter(), Counter(), 0, 0
    classes = {j: [k for k in range(28) if (k*j-4*(j//2)) % 7 == 0 and
                   (k%4 in (0, 1) or (k%4 == 3 and j in (3, 4)))] for j in range(2, 6)}
    for data in json.loads((ROOT/"results/period_three_languages.json").read_text()):
        j, sums = graph(data)
        k, rem = divmod(data["base"]-1, 49)
        require(not rem and k%28 in classes[j], "period-three class")
        counts[j] += 1
        neutral.update(dict(enumerate(sums)))
        vertices += data["vertices"]
        edges += len(data["arcs"])
    rows = [literal(family) for family in catalogue().values()
            if family.schedule.count("1") == 1]
    return dict(classes=classes, by_numerator=counts, vertices=vertices, edges=edges,
                neutral_by_phase=neutral, literal_witnesses=len(rows),
                literal_layers=sum(s["layers"] for s in rows),
                longer_periods=[s for s in rows if s["period"] > 3])


if __name__ == "__main__":
    report = verify()
    REPORT.write_text(json.dumps(report, indent=2)+"\n")
    print(report)
