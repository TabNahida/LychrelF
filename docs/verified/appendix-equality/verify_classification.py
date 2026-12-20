#!/usr/bin/env python3
"""Independent verification of decimal records by word and integer arithmetic."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from operator import add

PAIR = bytes(max(0, i-96) for i in range(256))
from hashlib import sha256
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
GROWTH = tuple(map(int, "00001010100010101001001010101010101001010100100101010"))
HITS = (1,2,3,4,6,9,10,11,12,16,18,53)
A = tuple((0,d,d) for d in GROWTH)
B = A[:49] + ((1,1,8), (1,1,0), (1,1,1)) + A[52:]
Z = ((0,0,0),)*53
TYPES = (A, B, Z)


def check(value, message):
    if not value:
        raise ValueError(message)


def move(q, t, left):
    """Compute both successor words and optionally the crossing state.

    q holds raw opposing sums. Decimal place values aggregate carries.
    The left input records incoming low carry, outgoing high carry,
    and (only during growth) the preceding high output digit.
    """
    k = len(q)
    c, h, prev = left[t]
    grow = GROWTH[t]
    lo = 0
    hi = 0
    for v,u in zip(q,reversed(q)):
        hi = hi*10+v
        lo = lo*10+u
    low = str(lo+c).zfill(k)[::-1][:k].encode()
    scale = 10**k
    for e in (0,1):
        top, block = divmod(hi+e, scale)
        if top != h:
            continue
        high = str(block).zfill(k).encode()
        if grow:
            high = bytes([48+prev])+high[:-1]
        if t+1 in HITS and low != high:
            continue
        q2 = bytes(map(add,low,high)).translate(PAIR)
        yield q2, e


def crossing(q, j, e, left, t):
    """At a cut, compute both outgoing carries from the two entire subblocks."""
    c = left[t][0]
    low = 0
    for x in reversed(q[:j]):
        low = 10*low+x
    high = 0
    for x in q[j:]:
        high = 10*high+x
    h = (high+e)//10**(len(q)-j)
    return ((low+c)//10**j, h, (q[j-1]+h)%10 if GROWTH[t] else 0)


def bridge(kind, dest):
    """Verify a fixed path for pasting copies without any free carry choices."""
    v = b"\0" if kind==2 else b"\1\0\0\0\1"+bytes(19 if dest==1 else 21)
    left, right = TYPES[kind], TYPES[dest]
    for t in range(53):
        e = right[t][1]
        nxt = [s for s,x in move(v,t,left) if x==e]
        check(len(nxt)==1 and crossing(v,len(v),e,left,t)==right[t],"bridge")
        v = nxt[0]
    return True


def target(kind, prefix):
    if kind==2:
        return (1, 0 if prefix[1] else 2)
    if len(prefix) >= 25 and prefix[:24] == b"\1\0\0\0\1"+bytes(19):
        if prefix[24]:
            return 24, 1
        if len(prefix)>=27 and not prefix[25]:
            return 26, 0 if prefix[26] else 2
    return 0, 3


def partition(kind, raw, deep=True):
    """Resolve every branch. A status 2 row just splits into both bits.

    0 excludes the prefix; 1 proves every continuation that meets
    the required visits passes through the stated outgoing boundary.
    """
    rows = {}
    for line in raw.splitlines():
        k,d,s = line.split()
        w = bytes(x-97 for x in k)
        check(2<=len(w)<=45 and w[0]==int(kind!=2) and max(w)<=1
              and w not in rows and int(d)==target(kind,w)[1]
              and int(s) in range(3),"bad row")
        rows[w]=int(s)
    root = bytes([int(kind!=2)])
    pending = [root]
    seen = set()
    while pending:
        p = pending.pop()
        for v in (p+b"\0",p+b"\1"):
            check(v in rows,"coverage")
            seen.add(v)
            if rows[v]==2:
                pending.append(v)
    check(len(seen)==len(rows),"unreachable branch")
    counts = Counter(rows.values())
    left = TYPES[kind]
    if deep:
        for k in sorted({len(w) for w in seen}):
            for cut,goal in sorted({target(kind,w) for w in seen if len(w)==k}):
                # Propagate a bitset of origin words and one flag for
                # any path already disagreeing with the expected exit.
                seeds=[w for w,s in rows.items() if len(w)==k and
                       target(kind,w)==(cut,goal) and s!=2]
                if not seeds:
                    continue
                initial={w:1<<(i+1) for i,w in enumerate(seeds)}
                expected=sum(initial[w] for w in seeds if rows[w]==1)
                live=initial
                for t in range(53):
                    after={}
                    for q,tag in live.items():
                        for nxt,e in move(q,t,left):
                            bad=bool(cut and crossing(q,cut,e,left,t)!=TYPES[goal][t])
                            after[nxt]=after.get(nxt,0)|tag|int(bad)
                    live=after
                    if not live:
                        break
                found=0
                for tag in live.values():
                    found |= tag
                check(found==expected,"boundary or exclusion")
            if k%10==0:
                print("Checked", "ABZ"[kind], "through", k, flush=True)
    return dict(rows=len(rows), excluded=counts[0], accepted=counts[1], internal=counts[2],
                depth=max(map(len,rows)), sha256=sha256(raw).hexdigest())


def word_table(path):
    tables={}
    for line in path.open("rb"):
        u,*p=line.split()
        key=bytes(d-97 for d in u)
        tables[key]=bytes(map(int,p))
    for j in range(18,0,-1):
        for key in [w for w in tables if len(w)==j]:
            x=key[:-1]
            p=tables[key]
            tables[x]=p if x not in tables else bytes(map(max,zip(p,tables[x])))
    return tables


def successors(w):
    k=len(w)
    lo=hi=0
    for a,b in zip(w,reversed(w)):
        hi=hi*10+a
        lo=lo*10+b
    low=str(lo).zfill(k)[::-1][:k].encode()
    for e in (hi,hi+1):
        s=str(e).encode()
        high=s[:k]
        yield bytes(map(add,low,high)).translate(PAIR),int(low==high),int(len(s)>k)


def explore(prices,level,words):
    exact=level==18
    states=0

    memo=[{} for _ in range(54)]
    def search(w,t,r):
        key=(w,r)
        tab=memo[t]
        if key not in tab:
            tab[key]=query(w,t,r)
        return tab[key]

    def query(w,t,r):
        nonlocal states
        if r==0:
            return (0,0,0,0)
        if r>t:
            return None
        v=w
        while v not in prices:
            v=v[:-1]
        if t+prices[v][r-1]<53:
            return None
        states+=1
        marks=None
        for nxt,hit,growth in successors(w):
            out=search(nxt,t-1,r-hit)
            if out is None:
                continue
            if not exact:
                return out
            if marks is None:
                marks=[0]*4
            for j,p in enumerate(out):
                marks[j]|=p
            marks[hit]|=1<<(53-t)
            marks[2+growth]|=1<<(53-t)
        return marks

    new=[]
    classes=[0]*4
    for w in words:
        for j in range(not w,19):
            v=w+bytes([j])
            out=search(v,53,12)
            if out is not None:
                new.append(v)
                for i,p in enumerate(out):
                    classes[i]|=p
    memo.clear()
    if exact:
        for x,y in (classes[:2],classes[2:]):
            check(x&y==0 and x|y==(1<<53)-1,"nonunique event")
        check(classes[1].bit_count()==12,"hit count")
    return new,states,classes


def small(words):
    trials=[]
    for n in range(1,37):
        for w in words:
            q=[None]*n
            ok=True
            for j,a in enumerate(w):
                if j>=n:
                    ok &= a==0
                elif q[j] not in (None,a) or q[n-1-j] not in (None,a):
                    ok=False
                else:
                    q[j]=q[n-1-j]=a
            if not ok or (n%2 and q[n//2]%2):
                continue
            check(None not in q,"incomplete")
            start=sum(x*10**j for j,x in enumerate(q))
            x=start
            hits=[]
            for t in range(1,54):
                if str(x)==str(x)[::-1]:
                    hits.append(t)
                x+=int(str(x)[::-1])
            trials.append(dict(width=n,first=start,visits=hits))
    return trials


def solve(prices,raw):
    lines=iter(raw.splitlines())
    words=[b""]
    levels=[]
    for k in range(1,19):
        words,states,masks=explore(prices,k,words)
        check(next(lines)==f"{k} {states} {len(words)}".encode(),"counts")
        for w in words:
            check(next(lines)==bytes(x+97 for x in w),"prefix")
        print("Depth",k,"kept",len(words),"from",states,"states",flush=True)
        levels.append(len(words))
    check(list(lines)==[str(masks[i]).encode() for i in (1,3)],"marks")
    events=[[j+1 for j in range(53) if v>>j&1] for v in masks]
    check(tuple(events[1])==HITS and events[3]==[j+1 for j,d in enumerate(GROWTH) if d],"schedule")
    cases=small(words)
    check([r["width"] for r in cases if len(r["visits"])==12]==[5,29,*range(31,37)],"small widths")
    return dict(levels=levels,hit=events[1],overflow=events[3],prefixes=[list(w) for w in words],
                small=cases)



def by_width(raw):
    def count(d):
        arr=[0]*257
        # D = z^24 + z^26/(1-z). Form the central gap first,
        # then add a mirrored pair with two copies of the same gap.
        for n in range(5,len(arr)):
            arr[n]=int(n==5)+d*int(n==29 or n>=31)
            arr[n]+=d*d*sum(arr[n-2*g] for g in range(24,(n-5)//2+1) if g!=25)
        return arr
    strict=count(1)
    positive=count(2)
    output=["width,positive_12_by_53,including_start_12_by_52"]
    for j in range(1,257):
        output.append(f"{j},{positive[j]},{strict[j]}")
    check(raw==("\n".join(output)+"\n").encode(),"enumeration")
    return dict(maximum=256, palindrome_trajectories=sum(strict),
                starts_through_width_200=sum(positive[:201]), positive=sum(positive),
                at_width_256=[positive[256],strict[256]])


def controls():
    data=(HERE/"boundary0.txt").read_bytes()
    bad=[("coverage",data.split(b"\n",1)[1]),("bad row",data+data),
         ("unreachable branch",b"ba 3 0\n"+data.split(b"\n",1)[1])]
    reasons=[]
    for why,content in bad:
        try:
            partition(0,content,deep=False)
        except ValueError as exc:
            check(str(exc)==why,str(exc))
            reasons.append(why)
        else:
            raise ValueError("accepted broken tree")
    return reasons


def native(compiler,prices):
    flags=["-O3"] if compiler=="g++" else ["-O2","-fsanitize=undefined","-fno-sanitize-recover=all"]
    with tempfile.TemporaryDirectory() as folder:
        tmp=Path(folder)
        for stem in ("schedule","crossings","placements"):
            subprocess.run([compiler,"-std=c++20","-Wall","-Wextra","-Werror",*flags,
                            HERE/(stem+".cpp"),"-o",tmp/stem],check=True)
        with prices.open("rb") as inp:
            s=subprocess.run([tmp/"schedule"],stdin=inp,capture_output=True,check=True)
        check(s.stdout==(HERE/"schedule.txt").read_bytes(),"native schedule")
        for i in range(3):
            s=subprocess.run([tmp/"crossings",str(i)],capture_output=True,check=True)
            check(s.stdout==(HERE/f"boundary{i}.txt").read_bytes(),"native crossing")
        s=subprocess.run([tmp/"placements"],capture_output=True,check=True)
        check(s.stdout==(HERE/"counts.csv").read_bytes(),"native placement")
    return compiler


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    p.add_argument("--saved",action="store_true",help="only the independent Python checks")
    p.add_argument("--parallel",action="store_true")
    args=p.parse_args()
    pricefile=HERE.parent/"appendix-peaks"/"prices.txt"
    digest=sha256(pricefile.read_bytes()).hexdigest()
    check(digest=="58103eb9c45b8e0503bb9354044b196dbb9f24cf8b7d1f56785f338ca3e94497",
          "wrong cost table")
    if not args.saved:
        with ThreadPoolExecutor(2 if args.parallel else 1) as pool:
            for c in pool.map(lambda c:native(c,pricefile),("g++","clang++")):
                print(c,"reproduced the schedule, cuts and counts",flush=True)
    files=["schedule.cpp","schedule.txt","crossings.cpp","placements.cpp","counts.csv",
           "boundary0.txt","boundary1.txt","boundary2.txt",Path(__file__).name]
    result=dict(prices_sha256=digest,sha256={f:sha256((HERE/f).read_bytes()).hexdigest() for f in files})
    result["rejected"]=controls()
    result["counts"]=by_width((HERE/"counts.csv").read_bytes())
    result["records"]=solve(word_table(pricefile),(HERE/"schedule.txt").read_bytes())
    result["necessity"]={"ABZ"[i]:partition(i,(HERE/f"boundary{i}.txt").read_bytes()) for i in range(3)}
    result["sufficiency"]=["ABZ"[i]+"ABZ"[d] for i in range(3) for d in range(3)
                             if not (i==2 and d==1) and bridge(i,d)]
    check(len(result["sufficiency"])==8,"bridges")
    path=HERE/"equality.json"
    if args.write:
        path.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    check(json.loads(path.read_bytes())==result,"report")
    print("Verified the record schedule, three prefix partitions and eight transitions")
    print("Verified",result["counts"]["palindrome_trajectories"],"palindrome placements by recurrence")


if __name__=="__main__":
    main()
