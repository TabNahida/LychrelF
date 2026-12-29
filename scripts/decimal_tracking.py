"""Decimal agreement at spacing twelve with a changing comparison depth.

Construct the exterior choices, replay the C++ searches with independent
arithmetic, and check the finite maps certifying the unbounded layer loop.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from functools import cache
from itertools import product
from math import prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402
from scripts import decimal_bounds as db, decimal_halves as halves  # noqa: E402
from scripts import decimal_lifetime as dl, decimal_streams as streams  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_tracking.json"
TREE = ROOT/"results/decimal_tracking.txt"
BITS = streams.TWELVE
MODES = paired.modes(BITS)
QUERIES = {3:2, 4:2, 9:3, 10:3, 11:4, 13:6, 15:8}


@cache
def digits(a,b):
    return paired.labels(10, MODES, a, b)


def pairs(path,i):
    return tuple(digits(a,b)[i] for a,b in zip(path,path[1:]))


def wrap(row, center=""):
    return ("".join(str(a) for a,b in row) + center +
            "".join(str(b) for a,b in reversed(row)))


def rotate(path,j):
    return tuple(dl.rotate(x,j) for x in path)


class Exterior:
    def __init__(self):
        _, proof = dl.exterior(12)
        check(proof["forced"]==71 and proof["phase_prefix"]==53, "cutoff")
        graph = streams.radial(BITS)
        live,_,_ = streams.live_graph(BITS)
        paths = [((),)]
        for _ in range(53):
            paths = [p+(y,) for p in paths for y in live[p[-1]]]
        regular = [p for p in paths if paired.carry_word(10, MODES, p[-1]) is None]
        path, = [p for p in regular if halves.phase(wrap(pairs(p,0)))==0]
        check(len(regular)==3 and set(regular)=={rotate(path,i) for i in (0,4,8)},
              "unexpected phase rotations")
        check(len({tuple(map(sum,pairs(path,i))) for i in range(12)})==12,
              "regular phases indistinguishable")
        self.head = path[:35]
        self.ring = path[34:43]
        for i, (h,u,v,l) in enumerate(halves.frames()):
            check(wrap(pairs(path,i))==h+u*2+u[:1]+v[-1:]+v*2+l,"cycle digits")

        @cache
        def reach(x):
            check(x not in live, "late return to a live branch")
            return max((1+reach(y) for y in graph[x]),default=0)
        tails = []
        for j,x in enumerate(self.ring):
            y = self.ring[(j+1)%9]
            check(live[x]==[y] and dl.rotate(x,4)==self.ring[(j+3)%9], "cycle")
            tails.append(max((1+reach(t) for t in graph[x] if t!=y),default=0))
        check(max(tails)==7,"excursion length")
        self.profile = dict(schedules=proof["schedules"], paths=proof["paths"],
                            regular=len(regular), cycle_tail=tails)
        self.data = []
        shells = {}
        for d in range(71,80):
            choices = [(self.at(d-7),)]
            for _ in range(7):
                choices = [p+(y,) for p in choices for y in graph[p[-1]]]
            shells[d%9] = set(choices)
            for i in range(12):
                for p in choices:
                    self.data.append((d,i,p,tuple(map(sum,pairs(p,i)))))
        for d,choices in shells.items():
            check({rotate(p,4) for p in choices}==shells[(d+3)%9], "tail rotation")
        self.edges = self.connections()
        self.profile.update(shells=[len(shells[d%9]) for d in range(71,80)],
                            cases=len(self.data),
                            transitions=sum(len(row) for pair in self.edges for row in pair))

    def at(self,d):
        return self.ring[(d-34)%9]

    def connections(self):
        """At the next round the cut has advanced by one or two pairs."""
        match = defaultdict(list)
        for j,(d,i,p,q) in enumerate(self.data):
            for a in (1,2):
                match[d%9,i,a,q[:-a]].append((j,q[-a:]))
        out = []
        for d,i,p,q in self.data:
            row = []
            for a in (1,2):
                regular = tuple(sum(digits(self.at(t),self.at(t+1))[i])
                                for t in range(d-7,d-7+a))
                row.append(match[(d+a)%9,i,a,q[a:]] if q[:a]==regular else [])
            out.append(row)
        return out

    def write_small(self,file):
        with file.open("w") as stream:
            print(len(self.data),file=stream)
            for (d,i,p,_),row in zip(self.data,self.edges,strict=True):
                print(d,i,*(x for cut in dl.rotate(p[-1],i) for x in cut),file=stream)
                for branch in row:
                    print(len(branch),*(x for v,q in branch for x in (v,*q)),file=stream)

    def seed(self,j,d,mid):
        """Construct the only possible literal exterior from the final phase."""
        base,i,p,_ = self.data[j]
        check(d>=53 and (d-base)%3==0, "depth class")
        k = (d-base)//3
        arm = self.head + tuple(self.at(h) for h in range(35,d-6))
        check(arm[-1]==rotate(p,4*k%12)[0], "join")
        return wrap(pairs(arm,(i-4*k)%12)+pairs(p,i),mid)


def actions(i,p,f):
    """Move the cut from d-2 to d-2+(1+f), advancing at each L."""
    gates = []
    j = 5
    advance = 1+f
    for t,bit in enumerate(dl.rotate(BITS,i)):
        r = (i+t)%12
        a,b = p[j][r]
        mode = "O"
        if bit=="1":
            mode = "L" if f else "H"
            if f:
                high,low = digits(p[j],p[j+1])[(r+1)%12]
                a -= high
                b -= low
                j += 1
            f ^= 1
        gates.append((mode,pack(mode,(a,b))))
    check(j==5+advance, "wrong cut speed")
    return tuple(gates)


def encode(seq):
    check("".join(g for g,v in seq)=="LOOOHOOO", "group phase")
    return sum(v<<s for (g,v),s in zip(seq,(0,5,7,9,11,16,18,20),strict=True))


def moving_graph(ex):
    """Steps at the ends of the time interval can form incomplete groups."""
    ids, edges = {},set()
    def index(key):
        return ids.setdefault(key,len(ids))
    sink = index(None)
    table = {}
    for j,(d,i,p,q) in enumerate(ex.data):
        for f in (0,1):
            seq = actions(i,p,f)
            table[j,f] = (index((i,d,f,q,seq)),seq)
    for (j,f),(s,seq) in table.items():
        first = next(t for t,(mode,v) in enumerate(seq) if mode=="L")
        if first<=4:
            edges.add((s,sink,encode(seq[first:first+8])))
        for k,_ in ex.edges[j][f]:
            end,more = table[k,1-f]
            chain = seq+more
            start = s
            for t in range(first,12,8):
                u = encode(chain[t:t+8])
                stop = index((s,u)) if t+8<12 else end
                edges.add((start,stop,u))
                start = stop
    return len(ids),edges


def unpack(mode, v):
    return (-(v%2), v//2-9) if mode=="L" else (v//2-1, v%2)


def pack(mode, cut):
    a,b = cut
    v = 2*(b+9)-a if mode=="L" else 2*(a+1)+b
    check(0<=v<(4 if mode=="O" else 22) and unpack(mode,v)==cut, "gate")
    return v


@cache
def demand(u):
    q, = paired.local(10, "L", unpack("L", u & 31))
    return q


@cache
def half(mode, w, q):
    """One shift followed by three ordinary steps. Work from input to output."""
    rows = [(q, 0)]
    for gate, start, mask in ((mode,0,31), ("O",5,3), ("O",7,3), ("O",9,3)):
        here = unpack(gate, w >> start & mask)
        table = paired.local(10, gate, here)
        rows = [(s, u + (pack(gate, child)<<start)) for x,u in rows
                for s,child,*_ in table.get(x, ())]
    return rows


@cache
def finish(u):
    # At width one, the low shift has to give the empty word.
    z, odd = divmod(demand(u & 31), 2)
    if odd:
        return -1
    scale = 10
    for j, mode in enumerate("LOOOHOOO"):
        a,b = unpack(mode, u & (3 if mode=="O" else 31))
        u >>= 2 if mode=="O" else 5
        z = 2*z + a*scale + b
        if mode=="L":
            if z:
                return -1
            scale = 1
        if mode=="H":
            scale = 10
        if not 0<=z<scale:
            return -1
    return 2*z


@cache
def left_sums(u):
    return {q for q,_ in half("L",u,demand(u & 31))}


@cache
def right_sums(u):
    return {q for q in range(19) if half("H",u,q)}


@cache
def children(u):
    start, end = u & 2047, u >> 11
    out = defaultdict(list)
    for q,a in half("L",start,demand(u & 31)):
        sums = left_sums(a)
        for t,b in half("H",end,q):
            v = a + (b<<11)
            if not sums.isdisjoint(right_sums(b)) or finish(v)>=0:
                out[t].append(v)
    return dict(out)


def height(edges):
    """Longest path in vertices. Every group, including the last, has a demand."""
    degree = [0]*len(edges)
    for row in edges:
        for j in row:
            degree[j] += 1
    queue = [j for j,n in enumerate(degree) if not n]
    rank = [1]*len(edges)
    for i in queue:
        for j in edges[i]:
            degree[j] -= 1
            rank[j] = max(rank[j],rank[i]+1)
            if not degree[j]:
                queue.append(j)
    check(len(queue)==len(edges), "cycle at width one")
    return max(rank)


def layers(file, n, initial):
    """Read only vertex maps. Independently construct all labelled edges."""
    def read(h, size):
        i,vertices,links,bound = map(int, stream.readline().split())
        mapping = list(map(int, stream.readline().split()))
        check(i==h and len(mapping)==size and 0<vertices<=size, "map size")
        check(set(mapping)-{-1}==set(range(vertices)), "bad map")
        return vertices,links,bound,mapping

    report = []
    with file.open() as stream:
        n, count, cap, m = read(0,n)
        check(-1 not in m, "initial vertex dropped")
        edges = {(m[i],m[j],u) for i,j,u in initial}
        for h in range(27):
            check(len(edges)==count, "wrong edge count")
            if h==22:
                previous = edges
            if h==26:
                check(previous==edges, "nonrepeating graph")
            demands = [set() for _ in range(n)]
            for i,j,u in edges:
                demands[i].add(demand(u & 31))
            ids = []
            k = 0
            for row in demands:
                ids.append({x:k+p for p,x in enumerate(sorted(row))})
                k += len(row)
            terminal = [set() for _ in range(k)]
            for i,j,u in edges:
                z = finish(u)
                if z in ids[j]:
                    terminal[ids[i][demand(u & 31)]].add(ids[j][z])
            bound = height(terminal)
            check(bound==cap<=3, "bad terminal bound")
            report.append([n,count,k,bound])

            if h==26:
                check(not stream.read().strip(), "additional maps")
                break

            n,count,cap,m = read(h+1,k)
            can_trim = h>=10 and (h-10)%4==0
            if not can_trim:
                check(-1 not in m, "unpaid deletion")
            out = set()
            incoming = bytearray(k)
            outgoing = bytearray(k)
            for i,j,u in edges:
                s = ids[i][demand(u & 31)]
                arcs = children(u)
                a = m[s]
                for q,t in ids[j].items():
                    if q not in arcs:
                        continue
                    incoming[t] = outgoing[s] = 1
                    b = m[t]
                    if a>=0 and b>=0:
                        for v in arcs[q]:
                            out.add((a,b,v))
            check(all(x>=0 or not incoming[i] or not outgoing[i] for i,x in enumerate(m)),
                  "internal vertex dropped")
            edges = out
    return report


@cache
def local_pre(mode,cut,y):
    return tuple((q,d) for q,row in paired.local(10,mode,cut).items()
                 for s,d,*_ in row if s==y)


@cache
def inverse(mode,cut,word):
    """Check allowed predecessors by joining the explicit forward digit table."""
    if not word:
        return ((),)
    return tuple((x,)+w for x,d in local_pre(mode,cut,word[0])
                 for w in inverse(mode,d,word[1:]))


def small(ex,m,rounds):
    # Viability on the exterior only. Restrict a prefix by all available
    # future constraints before enumerating the central digit.
    valid = [None, [set(range(len(ex.data))) for _ in range(2)]]
    for _ in range(2,rounds+1):
        valid.append([{j for j in valid[-1][f]
                       if any(u in valid[-1][1-f] for u,q in ex.edges[j][f])}
                      for f in range(2)])

    @cache
    def good(z,f,t,k):
        if not k:
            return {()}
        d,i,p,_ = ex.data[z]
        if t==1:
            check(k<=2, "terminal prefix")
            dest = set(product(range(19),repeat=k))
        else:
            dest = {q[:k]+w for y,q in ex.edges[z][f] if y in valid[t-1][1-f]
                    for w in good(y,1-f,t-1,max(0,k-len(q)))}
        for step in range(11,-1,-1):
            j = (i+step)%12
            dest = {x for v in dest for x in inverse(MODES[j],p[-1][j],v)}
            if not dest:
                break
        return dest

    def accepts(s,z,f,t):
        d,i,p,_ = ex.data[z]
        for step in range(12):
            j = (i+step)%12
            a,b = p[-1][j]
            value = int(s)+int(s[::-1])+a*10**len(s)+b
            n = len(s)+int(BITS[j])
            if not 0<=value<10**n:
                return False
            s = str(value).zfill(n)
        if t==1:
            return True
        q = tuple(int(s[j])+int(s[-1-j]) for j in range(f+1))
        return any(v==q and y in valid[t-1][1-f] and accepts(s[f+1:-f-1],y,1-f,t-1)
                   for y,v in ex.edges[z][f])

    counts,found = [],[]
    for f in (0,1):
        work = 0
        r = m+f-1
        for j in sorted(valid[rounds][f]):
            if ex.data[j][0]>73:
                continue
            for q in sorted(good(j,f,rounds,r//2)):
                for x in ("0123456789" if r%2 else [""]):
                    work += 1
                    if accepts(dl.sample(q,x),j,f,rounds):
                        found.append((j,f,q,x))
        counts.append(work)
        good.cache_clear()
        inverse.cache_clear()
    return counts,found


def witness(ex,j,f,q,x,m):
    """Rebuild the exterior literally. All choices of the inner splits
    have one first image. Enforce the 71-pair minimum separately.
    """
    base,i,p,outside = ex.data[j]
    mid = dl.sample(q,x)
    check(len(mid)==m+f-1, "initial gap")
    turns = QUERIES[m]
    variants = {}
    for d in range((142-len(mid)+1)//2,base+10):
        if (d-base)%3:
            continue
        w = ex.seed(j,d,mid)
        history = halves.images(w,12*turns)
        check(all(y!=y[::-1] for y in history), "palindrome in witness")
        matches = []
        for r in range(turns):
            a,b = history[12*r],history[12*r+12]
            k = (len(a)-m+1)//2
            check(len(b)==len(a)+3 and a[:k]==b[:k] and a[-k:]==b[-k:], "end digits")
            matches.append(k)
        if d>base:
            check(w==halves.pad(variants[d-3]["seed"]), "phase extension")
        # For d<71 the next few initial pairs have to equal the image
        # literally. Their sums are fixed, and they have one split each.
        extra = max(0,71-d)
        v = history[12]
        if extra and (dl.sums(v)[d:d+extra]!=q[:extra] or any(k<71 for k in matches[1:])):
            # The short boundary here cannot pass even the sum test.
            check(dl.sums(v)[d:d+extra]!=q[:extra], "another short boundary")
            continue
        if extra:
            a,b = d+extra,-d-extra
            w = v[:a]+w[a:b]+v[b:]
            check(halves.images(w,1)[1]==history[1], "new split")
            matches[0] = 71
        variants[d] = dict(seed=w, depths=matches,
                           count=prod(min(1+t,19-t) for t in q[extra:]))
    check(set(range(base,base+10,3))<=variants.keys(), "missing representatives")
    record = variants[base]
    return dict(depth=base, phase=i, sums=list(q), center=x, **record,
                boundary=[v for k,v in variants.items() if k<base])


def short_search(ex, file):
    lines = []
    cases = []
    trials = []
    for m,t in QUERIES.items():
        count,hits = small(ex,m,t)
        for f in (0,1):
            for j,g,q,x in hits:
                if g!=f:
                    continue
                cases.append(witness(ex,j,f,q,x,m))
                code = sum(a*19**k for k,a in enumerate(q))
                lines.append(f"hit {m} {f} {j} {code} {x or '-1'}")
            lines.append(f"tested {m} {f} {count[f]}")
        trials.append(dict(m=m, rounds=t, tested=count, hits=len(hits)))
        print("gap",m,"rounds",t,"checked",sum(count),"hits",len(hits),flush=True)
    check(sorted(lines)==sorted(file.read_text().splitlines()), "independent small search")
    check([r["hits"] for r in trials]==[0,1,0,6,0,0,0],"small minima")
    check({len(v["seed"]) for v in cases}=={145,156} and
          {len(b["seed"]) for v in cases for b in v["boundary"]}=={150}, "widths")
    check(len({v["seed"] for v in cases})==len(cases), "duplicate seeds")
    # Distinct outer digits or distinct central sums must also distinguish
    # all starts obtained by splitting the sums.
    total = defaultdict(int)
    keys = set()
    for v in cases:
        for record in [v]+v["boundary"]:
            w,d = record["seed"],record["depths"][0]
            key = len(w),w[:d],w[-d:],dl.sums(w)[d:],v["center"]
            check(key not in keys, "overlapping splits")
            keys.add(key)
            total[len(w)] += record["count"]
    check(total=={145:1,150:2340,156:13632},"literal counts")
    return dict(trials=trials,counts={str(k):v for k,v in sorted(total.items())},cases=cases)


def verify(folder,read=False):
    import json
    folder.mkdir(exist_ok=True,parents=True)
    ex = Exterior()
    # An even-width example of the already certified 747 insertion.
    entry, = (x for x in json.loads(halves.REPORT.read_text())["templates"]
              if x["middle"]==["","747"])
    word = halves.template(entry)
    while len(word)<142:
        word = halves.pad(word)
    check(len(word)==146 and halves.observe(12,word,1)==["","747"], "one round")

    scores = folder/"scores.txt"
    if not read:
        db.run("decimal_lifetime",12,0,source=TREE,output=scores)
    rows,neutral = dl.certify(scores,12,0)
    check(neutral["maximum"][9]<=-73, "neutral score")
    for n,t in ((2,2),(3,2),(4,2),(10,3)):
        check(not dl.candidates(12,rows,n,t), "short neutral case")
    del rows
    print("neutral prefixes checked",neutral["prefixes"],flush=True)
    n,edges = moving_graph(ex)
    image = folder/"maps.txt"
    path = folder/"branches.txt"
    out = folder/"small.txt"
    if not read:
        ex.write_small(path)
        db.run("decimal_tracking","small",source=path,output=out)
        source = folder/"initial.txt"
        with source.open("w") as f:
            print(n,len(edges),file=f)
            for edge in sorted(edges):
                print(*edge,file=f)
        db.run("decimal_tracking","layers",source=source,output=image)

    levels = layers(image,n,edges)
    print("layers 22 and 26 identical",levels[-1],flush=True)
    children.cache_clear()
    finish.cache_clear()
    stats = dict(vertices=n, edges=len(edges), labels=len({u for i,j,u in edges}),
                 levels=levels)
    return dict(exterior=ex.profile,partition=db.digest(TREE),neutral=neutral,
                groups=stats, one_round=word,short=short_search(ex,out))


def track_family(proofs, keys, name, x, depths, limit, *, four="enough4"):
    """Emit a twelve-step tracking certificate for one attaining family."""
    def word(s):
        return "["+",".join(s)+"]"

    i = halves.phase(x)
    steps = halves.images(x,12*len(depths))
    # DecimalTracking.ends reverses words of at most 64 digits.
    copies = 3 if len(steps[-1]) <= 186 else 4
    w = 34+9*copies
    enough = "enough" if copies == 3 else four
    check(len(steps[-1])-2*w <= 64 and min(depths) >= w, "tracking width")
    for t,y in enumerate(steps):
        h,u,v,l = halves.frames()[(i+t)%12]
        check(y.startswith(h+u*copies) and y.endswith(v*copies+l), "exterior shape")
    keys.append("DecimalTracking."+name)
    for j,d in enumerate(depths):
        a,b = steps[j*12],steps[j*12+12]
        left,right = word(a[w:d]),word(a[-d:-w])
        middle = a[d:-d]
        other = b[d:-d]
        check(b[w:d]==a[w:d] and b[-d:-w]==a[-d:-w], "stated agreement")
        m = len(middle)
        value = int(middle)+int(middle[::-1])
        ys = [int(v[w:-w]) for v in steps[12*j+1:12*j+12]]
        if not j:
            proofs.extend([f"theorem {name} (k : Nat) (x : Word 10)",
                           f"    (width : x.length = {m}) (sum : total x = {value}) :",
                           f"    Tracks {limit} {len(depths)} (num row{i} ({copies}+k)",
                           f"      ({left} ++ x ++ {right})) := by"])
        arg = "x" if j==0 else word(middle)
        inputs = "width sum" if j==0 else "(by decide +kernel) (by decide +kernel)"
        proofs.extend([f"  refine step (p:=row{i}) (k:={copies}+k) (a:={left})",
                       f"    (b:={right}) (x:={arg}) (u:={m}) (s:={value})",
                       f"    {word(other)}",
                       "    ["+",\n     ".join(str(y) for y in ys)+"]",
                       f"    edge{i} (by decide +kernel) ({enough} (by decide +kernel) k)",
                       f"    {inputs} (by decide +kernel) ?_"])
    proofs.extend(["  trivial",f"#print axioms {name}",""])


def programs(data):
    """An extension by six digits rotates the phase. Three rotations add
    one whole copy of each nine-digit block, parameterized by k in Lean.
    """
    def word(s):
        return "["+",".join(s)+"]"

    def header(module):
        return ["import "+module, "", "-- Generated by scripts/decimal_tracking.py.",
                "namespace DecimalTracking", "open Coded EndPattern DecimalLifetime",
                "set_option maxHeartbeats 14000000", "set_option maxRecDepth 16384", ""]

    frames = header("DecimalTracking")
    for i,row in enumerate(halves.frames()):
        frames.append(f"def row{i} : Row 10 := ⟨"+", ".join(map(word,row))+"⟩")
    offsets,carries = halves.WITNESSES[BITS][4:]
    frames.append("")
    for i in range(12):
        es = []
        for k in range(12):
            j = (i+k)%12
            es.append(f"⟨{BITS[j]},{offsets[j]+1},{carries[j]},row{(j+1)%12}⟩")
        frames += [f"def path{i} : List (Action 10) := [", "    "+",\n    ".join(es)+"]",
                   f"theorem edge{i} : exterior row{i} 12 row{i} 0 path{i} = true := by",
                   "  decide +kernel", ""]

    keys = []
    proofs = header("DecimalTrackFrames")
    for j,group in enumerate(data["short"]["cases"]):
        seed = group["seed"]
        cap = 4 if j==0 else 10
        for i in range(3):
            track_family(proofs, keys, f"template{j}_{i}",seed,[d+3*i for d in group["depths"]],cap)
            seed = halves.pad(seed)
        for rec in group["boundary"]:
            track_family(proofs, keys, f"short{j}",rec["seed"],rec["depths"],cap)
    end = ["end DecimalTracking",""]
    return {"DecimalTrackFrames":"\n".join(frames+end),
            "DecimalTrackExamples":"\n".join(proofs+end)}, keys


def proof(record, write):
    from scripts import proof_replay
    files, keys = programs(record)
    modules = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
               "RunCertificate", "EndAgreement", "EndPattern", "DecimalLifetime",
               "DecimalTracking", *files, "DecimalTrackBound")
    keys += ["DecimalTracking."+s for s in (
        "follow", "combine", "step", "enough", "cycle", "Certificate.bound",
        "Certificate.start", "room", "largeGap", "smallGap", "neutralGap")]
    for name, program in files.items():
        path = ROOT/"formal"/(name+".lean")
        if write:
            path.write_text(program)
        else:
            check(path.read_text() == program, "generated source "+name)
    with TemporaryDirectory() as tmp:
        report = proof_replay.verify(Path(tmp), modules, keys)
    inputs = [Path("formal")/(m+".lean") for m in modules]
    report["inputs"] = {str(f): proof_replay.replay.digest(ROOT/f) for f in inputs}
    store(ROOT/"results/decimal_tracking_lean.json", report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--keep", type=Path, help="retain scores, vertex maps and short searches")
    group.add_argument("--read", type=Path, help="check retained data without the solver")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        record = verify(args.keep or args.read or Path(tmp), args.read is not None)
    store(REPORT, record, args.write)
    if args.lean:
        proof(record, args.write)


if __name__ == "__main__":
    main()
