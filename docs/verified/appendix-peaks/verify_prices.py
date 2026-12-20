#!/usr/bin/env python3
"""Rebuild and independently verify the twelve-column visit certificate."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import subprocess
import tempfile
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

ROOT=Path(__file__).resolve().parent
TARGET=[1,2,3,4,6,8,10,11,12,16,18,53]


def check(ok, message):
    if not ok:
        raise ValueError(message)


def build(data):
    prices={}
    sizes=Counter()
    levels=Counter()
    for line in data.splitlines():
        parts=line.split()
        check(len(parts)==13,"width")
        w=parts[0]
        v=bytes(map(int,parts[1:]))
        check(1<=len(w)<=18 and 98<=w[0] and min(w)>=97 and max(w)<=115 and
              all(p+t<=53 for p,t in zip(v,TARGET)), "row")
        check(w not in prices, "duplicate")
        prices[w]=v
        levels[len(w)]+=1
        key=w
        while key:
            sizes[key]+=1
            key=key[:-1]
    check(sum(19**(18-len(w)) for w in prices)==18*19**17,"coverage")
    for k in range(17,-1,-1):
        keys=[b""] if not k else [w for w,s in sizes.items() if len(w)==k and s>1]
        for w in keys:
            check(w not in prices,"overlap")
            children=[prices.get(w+bytes([x])) for x in range(97+(not w),116)]
            check(None not in children,"missing subtree")
            prices[w]=bytes(map(max,zip(*children,strict=True)))
    check(list(prices[b""])==[53-t for t in TARGET],"initial values")
    return prices,sizes,levels


def check_moves(prices,sizes):
    # Whole decimal blocks, computed separately from the column sweeps.
    # For a source word of length k we know exactly k output pairs.
    # If these stop at an internal node, take its componentwise maxima.
    edges=matches=equal=0
    for w,p in prices.items():
        if not w or sizes[w]>1:
            continue
        k=len(w)
        hi=lo=0
        for a,b in zip(w,reversed(w)):
            hi=10*hi+a-97
            lo=10*lo+b-97
        low=str(lo).zfill(k)[::-1][:k].encode()
        for carry in (0,1):
            high=str(hi+carry)[:k].encode()
            key=bytes(x+y+1 for x,y in zip(low,high,strict=True))
            while key not in prices:
                key=key[:-1]
            v=prices[key]
            if low==high:
                matches+=1
                v=bytes([53])+v[:-1]
            for lhs,rhs in zip(p,v,strict=True):
                check(lhs+1>=rhs, "transition")
                equal+=lhs+1==rhs
            edges+=1
    return dict(edges=edges, matching=matches, tight_coordinates=equal)


def witness():
    times={}
    for n in [10000,1000150]:
        t=n
        hits=[]
        for k in range(1,54):
            t+=int(str(t)[::-1])
            if str(t)==str(t)[::-1]:
                hits.append(k)
        times[str(n)]=hits
    check([times["1000150" if j==5 else "10000"][j] for j in range(12)]==TARGET,
          "attainment")
    return times


def generate(prices,sizes,depth=18,bound=840,branch=72):
    def code(w):
        return int.from_bytes(prices[w],"little")
    def kids(w):
        return ((i,w+bytes([97+i])) for i in range(not w,19))
    def name(w):
        return w.decode()
    prelude="""import PeakScan

/-! Each row stores up to nineteen 96-bit cost vectors. Byte i of
the vector is the price for seeking the (i+1)-st palindrome. -/
namespace FourPhase.Prefix.Peaks
open Numeric
set_option maxRecDepth 24000
set_option maxHeartbeats 36000000
"""
    files={}
    def gen(w,out):
        packed=sum(code(x)<<(96*i) for i,x in kids(w) if sizes[x]==1)
        sub=[(i,gen(x,out)) for i,x in kids(w) if sizes[x]>1]
        if not sub:
            return f"(block {code(w)} {packed})"
        term=f"(slot {packed})"
        for i,t in reversed(sub):
            term=f"(item {i} {t} {term})"
        if len(sub)>=7:
            direct=dict(sub)
            term="(fan "+" ".join(direct.get(i,f"(.leaf {(packed>>(96*i))%2**96})")
                                   for i in range(19))+")"
        term=f"(.fork {code(w)} {term})"
        if sizes[w]>=branch or len(term)>2100:
            out.append(f"def f_{name(w)} : Tree := {term}")
            return "f_"+name(w)
        return term
    top=["(.leaf 0)"]
    imports=[]
    for i,w in kids(b""):
        out=[prelude]
        top.append(gen(w,out))
        out+=["end FourPhase.Prefix.Peaks",""]
        label=f"PeakData{i:02}"
        files[label+".lean"]="\n".join(out)
        imports.append("import "+label)
    files["PeakTable.lean"]="\n".join(imports+[
        "", "namespace FourPhase.Prefix.Peaks","open Numeric",
        "def deck : Nat → Tree := fan "+" ".join(top),
        "end FourPhase.Prefix.Peaks",""])
    def proof(w,body):
        digits=[x-97 for x in w]
        if w:
            l=sum(z*10**j for j,z in enumerate(digits))
            r=sum(z*10**j for j,z in enumerate(reversed(digits)))
            start=(f"theorem part_{name(w)} : scan (.fork initial deck) "
                   f"{depth-len(w)} f_{name(w)} {len(w)} {l} {r} = true := by")
            if sizes[w]<=bound:
                body.append(start+" decide +kernel")
                return
            lines=[start,"  apply attach","  apply all19"]
        else:
            lines=[f"theorem checked : Valid {depth-1} deck := by","  apply allLead"]
        for i,x in kids(w):
            if sizes[x]<branch:
                lines+=["  · decide +kernel"]
            else:
                if w:
                    proof(x,body)
                lines+=["  · apply takeCell","    · decide +kernel",f"    · exact part_{name(x)}"]
        body.append("\n".join(lines)+"\n")
    imports=[]
    for i,w in kids(b""):
        body=["""import PeakTable

/-! Verify the indicated leading sum in small kernel reductions. -/
namespace FourPhase.Prefix.Peaks
open Numeric
set_option maxRecDepth 36000
set_option maxHeartbeats 160000000
"""]
        proof(w,body)
        body+=["end FourPhase.Prefix.Peaks",""]
        label=f"PeakCheck{i:02}"
        imports.append("import "+label)
        files[label+".lean"]="\n".join(body)
    parts=imports+["", "namespace FourPhase.Prefix.Peaks"]
    proof(b"",parts)
    parts+=["#print axioms FourPhase.Prefix.Peaks.checked","end FourPhase.Prefix.Peaks",""]
    files["PeakCheck.lean"]="\n".join(parts)
    return files


def controls():
    mock = b"".join(bytes([a])+b" 52 51 50 49 47 45 43 42 41 37 35 0\n" for a in range(98,116))
    result = []
    for why, data in (("coverage",mock.split(b"\n",1)[1]), ("duplicate",mock+mock),
                      ("row",mock.replace(b" 52 ",b" 54 ",1)), ("transition",mock)):
        try:
            p,s,_ = build(data)
            check_moves(p,s)
        except ValueError as exc:
            check(str(exc)==why,str(exc))
        else:
            raise ValueError("accepted bad certificate")
        result.append(why)
    return result


def native(compiler):
    flags = ["-O3"] if compiler=="g++" else ["-O2","-fsanitize=undefined",
                                            "-fno-sanitize-recover=all"]
    messages = []
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        for part in ("search_records","merge_records"):
            subprocess.run([compiler,"-std=c++20","-Wall","-Wextra","-Werror",*flags,
                            ROOT/(part+".cpp"),"-o",tmp/part],check=True)
            with (tmp/(part+".txt")).open("wb") as dest:
                if part=="search_records":
                    proc=subprocess.run([tmp/part],stdout=dest,stderr=subprocess.PIPE)
                else:
                    with (tmp/"search_records.txt").open("rb") as src:
                        proc=subprocess.run([tmp/part],stdin=src,stdout=dest,stderr=subprocess.PIPE)
            check(proc.returncode==0,proc.stderr.decode()[-600:])
            messages.append([compiler,part,proc.stderr.decode().splitlines()[-1]])
        check((tmp/"merge_records.txt").read_bytes()==(ROOT/"prices.txt").read_bytes(),compiler)
    return messages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--saved",action="store_true",help="check saved prices without C++ search")
    parser.add_argument("--parallel",action="store_true")
    parser.add_argument("--write",action="store_true")
    args = parser.parse_args()
    if not args.saved:
        with ThreadPoolExecutor(2 if args.parallel else 1) as pool:
            for result in pool.map(native,("g++","clang++")):
                for row in result:
                    print(*row,flush=True)
    prices,sizes,levels = build((ROOT/"prices.txt").read_bytes())
    report = dict(check_moves(prices,sizes),leaves=sum(levels.values()),depth=max(levels),
                  counts={str(k):v for k,v in sorted(levels.items())},visits=witness(),
                  minimum_steps=TARGET,negative=controls())
    print("Checked",report["leaves"],"leaves and",report["edges"],"transitions",flush=True)
    files = generate(prices,sizes)
    for name,value in files.items():
        check((ROOT/name).read_bytes()==value.encode(),name)
    names = ["prices.txt","search_records.cpp","merge_records.cpp",
             Path(__file__).name,"PeakScan.lean",*files]
    report["sha256"]={x:sha256((ROOT/x).read_bytes()).hexdigest() for x in names}
    path=ROOT/"prices.json"
    if args.write:
        path.write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
    check(json.loads(path.read_bytes())==report,"report")
    print("Rejected",", ".join(report["negative"]))
    print("Verified all record times, both examples and",len(files),"generated Lean sources")


if __name__=="__main__":
    main()
