"""Bounded exploration of partial stationary prefixes; not a graph census.

Compile and run both deterministic selections by default. --review-only reads
saved records and reruns four independent integer-arithmetic trajectories.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.auxiliary_stationary_rays import root_cycle

CPP = ROOT/'scripts/explore_valthree_prefix_screen.cpp'
SCREEN = ROOT/'results/valthree_prefix_screen_records.txt'
SAMPLES = ROOT/'results/valthree_prefix_horizon_samples.txt'
REPORT = ROOT/'results/valthree_prefix_dynamics_exploration.json'
SCREEN_BASES = (515,3843,13971,17267,17987,29075,29475)
SAMPLE_BASES = (3843,4307,4595,5651,7587)
RESULT_FIELDS = ['base','width','parameter','first_undefined_map_or_zero',
                 'first_S_map_or_zero','earlier_horizon_prefix','later_horizon_prefix',
                 'max_prefix_at_any_checked_time','last_defined_time',
                 'last_defined_word_fnv1a64_le32','addition_columns']


def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()


def input_text(bases, patterns, sampled):
    rng = random.Random(20261026)
    out, forced_by_base = [], {}
    for b in bases:
        if sampled:
            forced = [(w,t) for w in (3,4) for t in sorted(rng.sample(
                list(range(1,b-(1 if w==3 else 3),2)),128))]
            burn,keep = 0,0
        else:
            forced = [(3,333),(3,415),(4,197)] if b==515 else []
            burn,keep = 128,8
        forced_by_base[b] = forced
        S = patterns[b]
        out.append(f'{b} {len(S)} {burn} {keep} {len(forced)} '+
                   ' '.join(map(str,S))+' '+' '.join(f'{w} {t}' for w,t in forced)+'\n')
    return ''.join(out),forced_by_base


def read(path):
    results,events,burns,totals = {},defaultdict(list),[],{}
    for line in path.read_text().splitlines():
        kind,*fields = line.split()
        if kind == 'BURN':
            b,w,total,failures=map(int,fields[:4])
            hist = {int(k):int(v) for k,v in (x.split(':') for x in fields[4:])}
            assert total == failures+sum(hist.values())
            burns.append(dict(base=b,width=w,vertices=total,failures=failures,
                              surviving_prefix_histogram=hist))
            continue
        row=list(map(int,fields))
        if kind == 'RESULT':
            assert len(row)==11 and tuple(row[:3]) not in results
            results[tuple(row[:3])] = row
        elif kind == 'EVENT':
            events[tuple(row[:3])].append(row[3:])
        elif kind == 'TOTAL':
            totals[row[0]] = dict(burn_addition_columns=row[1],extension_addition_columns=row[2])
        else:
            raise AssertionError(kind)
    assert set(events) == set(results)
    return results,events,burns,totals


def digits(value,width,b):
    out=[]
    for _ in range(width):
        value,d=divmod(value,b);out.append(d)
    assert value==0
    return out


def reverse(value,width,b):
    out=0
    for _ in range(width):
        value,d=divmod(value,b);out=b*out+d
    assert value==0
    return out


def hashword(ds):
    h=14695981039346656037
    for d in ds:
        for x in d.to_bytes(4,'little'):
            h=((h^x)*1099511628211)%2**64
    return h


def independent_trace(b,w,t,S):
    m,L=b//2,len(S);delta=int(t>m)
    value=2*t*(b+1)+1 if w==3 else 2*t*(b+1)**2+(2-delta)*b*b+3+delta
    width=w;time=0;failure=0;firstS=0;maxmatch=0;columns=0
    earlier=2*L+3-w;later=earlier+1;horizons=[-1,-1];events=[]
    while True:
        ds=digits(value,width,b)
        stop=min(L,width//2)
        match=next((j for j in range(stop) if ds[j]+ds[-j-1]!=S[j]),stop)
        maxmatch=max(maxmatch,match)
        e=[time,match,ds[match]+ds[-match-1] if match<width//2 else -1,
           S[match] if match<L else -1]
        if not events or events[-1][1]!=match:events.append(e)
        if match==L and not firstS:firstS=time
        if time==earlier:horizons[0]=match
        if time==later:horizons[1]=match;break
        first=value+reverse(value,width,b);columns+=width
        if first>=b**width:failure=time+1;break
        value=first+reverse(first,width,b)+1;columns+=width;width+=1;time+=1
    return [b,w,t,failure,firstS,*horizons,maxmatch,time,hashword(ds),columns],events


def summarize(records):
    rs,events,burns,totals=records
    out=[]
    for b in sorted(totals):
        rows=[r for k,r in rs.items() if k[0]==b]
        out.append(dict(base=b,extended_trajectories=len(rows),
            survives_both_horizons=sum(r[3]==0 for r in rows),
            horizon_prefix_histogram=dict(sorted(Counter(max(r[5:7]) for r in rows).items())),
            max_prefix_anytime=max(r[7] for r in rows),
            **totals[b]))
    loss=[]
    for key,ev in events.items():
        for previous,current in zip(ev,ev[1:]):
            if current[1]<previous[1]:
                loss.append(dict(vertex=key,time=current[0],drop=previous[1]-current[1],
                                 exposed_pair=current[1],error=current[2]-current[3]))
    return dict(bases=out,burn_records=burns,
        prefix_losses=len(loss),loss_drop_histogram=dict(Counter(x['drop'] for x in loss)),
        loss_error_histogram=dict(Counter(x['error'] for x in loss)),
        result_fields=RESULT_FIELDS,results=list(rs.values()),
        events=[dict(vertex=k,events=v) for k,v in events.items()])


def main():
    p=argparse.ArgumentParser();p.add_argument('--review-only',action='store_true');args=p.parse_args()
    patterns={};references=[]
    for b in sorted(set(SCREEN_BASES+SAMPLE_BASES)):
        walk=root_cycle(b);sites=[i for i,r in enumerate(walk) if r['second_sum']==b-1]
        assert len(sites)==1 and (b+5)%16==8
        patterns[b]=[r['input_symbol'] for r in walk]
        references.append(dict(base=b,pair_count=len(walk),critical_phase=sites[0],
            arithmetic_multiplier_is_identity=pow(4,2*len(walk),b//2)==1))
    sinputs,_=input_text(SCREEN_BASES,patterns,False)
    uinputs,forced=input_text(SAMPLE_BASES,patterns,True)
    if not args.review_only:
        with tempfile.TemporaryDirectory(prefix='valthree-prefix-') as tmp:
            binary=str(Path(tmp)/'screen')
            subprocess.run(['g++','-O3','-std=c++17',str(CPP),'-o',binary],check=True)
            for inputs,path in ((sinputs,SCREEN),(uinputs,SAMPLES)):
                with path.open('w') as out:
                    subprocess.run([binary],input=inputs,text=True,stdout=out,check=True)
    screen=read(SCREEN);samples=read(SAMPLES)
    assert len(screen[0])==114
    assert set(samples[0])=={(b,w,t) for b,vs in forced.items() for w,t in vs}
    assert len(samples[0])==1280
    for rs,_,_,_ in (screen,samples):
        assert all(r[4]==0 for r in rs.values())
        assert all(max(r[5:7])<5 for r in rs.values())
    checks=[]
    for key in ((515,4,225),(515,4,147),(3843,3,1739),(29075,3,1575)):
        actual,ev=independent_trace(*key,patterns[key[0]])
        assert actual==screen[0][key] and ev==screen[1][key],key
        checks.append(dict(vertex=key,result=actual,events=ev))
    counterexamples=[]
    for t in (225,147):
        key=(515,4,t);r=screen[0][key];ev=screen[1][key]
        intervals=[]
        for j,e in enumerate(ev):
            if e[1]>=5:
                end=ev[j+1][0]-1 if j+1<len(ev) else r[8]
                intervals.append([e[0],end])
        assert intervals
        counterexamples.append(dict(base=515,width=4,parameter=t,
            value=2*t*516**2+2*515**2+3,five_pair_intervals=intervals,
            horizon_times=[239,240],horizon_matches=r[5:7]))
    report=dict(schema='valthree-prefix-dynamics-exploration-v1',
        scope='two deterministic bounded selections; no new complete graph census',
        original_horizon_conjecture_resolved=False,
        time_uniform_four_pair_bound_disproved=True,
        arbitrary_auxiliary_termination_asserted=False,
        ordinary_lychrel_construction_asserted=False,
        references=references,counterexamples=counterexamples,
        screen=summarize(screen),uniform_samples=summarize(samples),
        independent_integer_reconstructions=checks,
        independent_integer_reconstruction_count=len(checks),
        random_seed=20261026,screen_burn_maps=128,screen_kept_per_width=8,
        uniformly_selected_per_width=128,
        input_sha256={'screen':hashlib.sha256(sinputs.encode()).hexdigest(),
                      'uniform_samples':hashlib.sha256(uinputs.encode()).hexdigest()},
        sources={str(x.relative_to(ROOT)):sha(x) for x in (CPP,Path(__file__),SCREEN,SAMPLES)})
    REPORT.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(screen_vertices=len(screen[0]),uniform_vertices=len(samples[0]),
                         counterexamples=counterexamples,integer_checks=len(checks))))

if __name__=='__main__':main()
