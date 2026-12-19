"""Exact base515 carry-summary collisions in two kernel trajectories.

This is a finite counterexample/checker package. Six-bit carry summaries close
spatial boundary conditions, but the displayed collisions show that they do
not by themselves close the temporal evolution of the first unmatched pair.
"""
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.auxiliary_stationary_rays import root_cycle

BASE=515
REPORT=ROOT/'results/valthree_carry_summary_collisions.json'
SCRIPT=Path(__file__)
S=[r['input_symbol'] for r in root_cycle(BASE)]


def value(ds):
    out=0
    for d in reversed(ds):out=BASE*out+d
    return out


def digits(x,n):
    out=[]
    for _ in range(n):x,d=divmod(x,BASE);out.append(d)
    assert x==0
    return out


def reverse(x,n):
    out=0
    for _ in range(n):x,d=divmod(x,BASE);out=BASE*out+d
    assert x==0
    return out


def add(a,incoming):
    out=[];carries=[incoming]
    for x,y in zip(a,reversed(a)):
        c,d=divmod(x+y+carries[-1],BASE)
        carries.append(c);out.append(d)
    return out,carries


def phi(a):
    """Order: epsilon0, eta00, eta01, epsilon1, eta10, eta11."""
    ans=[]
    for alpha in (0,1):
        v,c=add(a,alpha);ans.append(c[-1])
        ans.extend(add(v,beta)[1][-1] for beta in (0,1))
    return ''.join(map(str,ans))


def integer_phi(a):
    n=len(a);q=BASE**n;x=value(a);xr=reverse(x,n);ans=[]
    for alpha in (0,1):
        epsilon,v=divmod(x+xr+alpha,q);ans.append(epsilon)
        twice=v+reverse(v,n)
        ans.extend((twice+beta)//q for beta in (0,1))
    return ''.join(map(str,ans))


def prefix(a):
    stop=min(len(S),len(a)//2)
    return next((j for j in range(stop) if a[j]+a[-1-j]!=S[j]),stop)


def word_hash(a):
    return hashlib.sha256(b''.join(d.to_bytes(4,'little') for d in a)).hexdigest()


def record(a,label,time):
    n=len(a);k=prefix(a);assert k<n//2
    v,c=add(a,0);assert c[-1]==0
    y,e=add(v,1);y.append(e[-1]);nk=prefix(y);assert nk<len(y)//2
    vi=value(a)+reverse(value(a),n)
    assert vi<BASE**n and vi==value(v)
    assert value(y)==vi+reverse(vi,n)+1
    src=[c[k],c[n-k],e[k],e[n-k],y[n-k]]
    tar=[c[k+1],c[n-k-1],e[k+1],e[n-k-1],y[n-k-1]]
    s=a[k]+a[n-k-1]
    ca,cd,ce,cf,p=src;A,D,E,F,pp=tar
    u=s+ca-BASE*A;z=s+D-BASE*cd
    low=u+z+ce-BASE*E
    assert low==y[k] and pp==u+z+F-BASE*cf
    allcuts=[]
    for j in range(n//2+1):
        C=a[j:n-j];ph=phi(C);assert ph==integer_phi(C)
        # A literal center with its actual incoming carries predicts both
        # outgoing carries, even if its first sum overflows the local width.
        assert int(ph[3*c[j]])==c[n-j]
        assert int(ph[3*c[j]+1+e[j]])==e[n-j]
        allcuts.append(ph)
    ph=allcuts[k];tail=allcuts[k+1]
    Cnext=y[nk:len(y)-nk];Cnexttail=y[nk+1:len(y)-nk-1]
    nextphi=phi(Cnext);nexttail=phi(Cnexttail)
    assert nextphi==integer_phi(Cnext) and nexttail==integer_phi(Cnexttail)
    r=dict(label=label,time=time,source_width=n,prefix_pairs=k,
        first_unmatched_sum=s,inner_actual_carries=[D,F],raw_source=src,raw_target=tar,
        current_center_phi=ph,tail_phi=tail,next_prefix_pairs=nk,
        next_first_unmatched_sum=y[nk]+y[-1-nk],next_center_phi=nextphi,
        next_tail_phi=nexttail,emitted_current_pair=low+p,
        source_sha256=word_hash(a),output_sha256=word_hash(y),all_cut_phi=allcuts,
        source_outer_sums=[a[j]+a[-j-1] for j in range(min(8,n//2))],
        output_outer_sums=[y[j]+y[-j-1] for j in range(min(8,len(y)//2))])
    return r,y


def key(r,mode):
    if mode=='tail_only':
        return (r['prefix_pairs'],r['first_unmatched_sum'],r['tail_phi'])
    out=(r['prefix_pairs'],r['first_unmatched_sum'],r['current_center_phi'])
    if mode in ('two_phi','all_local'):
        out+=(r['tail_phi'],)
    if mode=='all_local':
        out+=tuple(r['inner_actual_carries'])+tuple(r['raw_source'])+tuple(r['raw_target'])
    return out


def collision_summary(rows,mode):
    groups=defaultdict(list)
    for r in rows:groups[key(r,mode)].append(r)
    outcomes={}
    for field in ('next_prefix_pairs','next_first_unmatched_sum','next_center_phi','next_tail_phi'):
        different=[vs for vs in groups.values() if len({r[field] for r in vs})>1]
        outcomes[field]=dict(group_count=len(different),groups=[
            [dict(label=r['label'],time=r['time'],source_width=r['source_width'],
                  outcome=r[field]) for r in vs] for vs in different])
    return dict(distinct_states=len(groups),repeated_groups=sum(len(v)>1 for v in groups.values()),
                outcomes=outcomes)


def main():
    rows=[];words={};all_inventory=Counter();stationary_inventory=Counter();first_witness={}
    for T in (225,147):
        a=digits(2*T*516**2+2*BASE**2+3,4)
        for time in range(241):
            r,y=record(a,T,time);rows.append(r);words[(T,time)]=a
            for j,ph in enumerate(r['all_cut_phi']):
                all_inventory[ph]+=1
                if j<=r['prefix_pairs']:stationary_inventory[ph]+=1
                first_witness.setdefault(ph,dict(label=T,time=time,cut=j,
                    center_width=len(a)-2*j,center_digits_low_first=a[j:len(a)-j]))
            a=y
    assert len(rows)==482 and sum(all_inventory.values())==30246
    assert len(all_inventory)==10 and len(stationary_inventory)==4
    collisions={mode:collision_summary(rows,mode) for mode in ('one_phi','tail_only','two_phi','all_local')}
    full=collisions['all_local']['outcomes']
    assert full['next_prefix_pairs']['group_count']==0
    assert full['next_first_unmatched_sum']['group_count']==5
    assert full['next_center_phi']['group_count']==4
    assert full['next_tail_phi']['group_count']==36
    by_id={(r['label'],r['time']):r for r in rows}
    actual_pair=[by_id[(225,34)],by_id[(147,20)]]
    assert key(actual_pair[0],'all_local')==key(actual_pair[1],'all_local')
    assert [r['next_first_unmatched_sum'] for r in actual_pair]==[990,686]
    actual_witnesses=[]
    for r in actual_pair:
        a=words[(r['label'],r['time'])]
        _,out=record(a,r['label'],r['time'])
        actual_witnesses.append(dict(record=r,source_digits_low_first=a,
            source_value_decimal=str(value(a)),output_digits_low_first=out))
    birth_pair=[by_id[(225,153)],by_id[(147,161)]]
    assert key(birth_pair[0],'all_local')==key(birth_pair[1],'all_local')
    assert [r['next_first_unmatched_sum'] for r in birth_pair]==[621,441]
    birth_witnesses=[]
    for r in birth_pair:
        a=words[(r['label'],r['time'])]
        _,out=record(a,r['label'],r['time'])
        birth_witnesses.append(dict(record=r,source_digits_low_first=a,
            source_value_decimal=str(value(a)),output_digits_low_first=out))
    constructed=[]
    for j,C in enumerate(([128,300,127],[128,350,127])):
        r,out=record(C,f'canonical_width_three_{j}',0)
        constructed.append(dict(record=r,source_digits_low_first=C,
            source_value_decimal=str(value(C)),output_digits_low_first=out))
    p0,p1=[r['record'] for r in constructed]
    assert p0['source_width']==p1['source_width']==3
    assert key(p0,'all_local')==key(p1,'all_local')
    assert [r['output_digits_low_first'] for r in constructed]==[[512,170,511,0],[512,370,511,0]]
    assert [p0['next_first_unmatched_sum'],p1['next_first_unmatched_sum']]==[681,881]
    assert p0['next_center_phi']!=p1['next_center_phi']
    # Same-width collisions were not found inside the two chosen actual kernel
    # traces; the constructed pair is a separate universal counterexample.
    same_width=defaultdict(list)
    for r in rows:same_width[(r['source_width'],)+key(r,'all_local')].append(r)
    same_width_divergences=sum(len({(r['next_prefix_pairs'],r['next_first_unmatched_sum'],
        r['next_center_phi'],r['next_tail_phi']) for r in vs})>1 for vs in same_width.values())
    assert same_width_divergences==0
    report=dict(schema='valthree-carry-summary-collisions-v1',base=BASE,pair_count=len(S),
        phi_order=['epsilon0','eta00','eta01','epsilon1','eta10','eta11'],
        observed_source_times=[0,240],actual_Q_maps_checked=482,
        all_radial_cuts_checked=sum(all_inventory.values()),
        every_cut_phi_independently_checked_by_integer_arithmetic=True,
        every_cut_actual_boundary_carries_checked=True,
        all_cut_phi_inventory=dict(sorted(all_inventory.items())),
        stationary_cut_phi_inventory=dict(sorted(stationary_inventory.items())),
        stationary_cut_definition='0<=j<=number of initially matching S pairs',
        first_actual_witness_of_each_phi=first_witness,
        compressed_state_modes={'one_phi':'(k,s,Phi_C)',
            'tail_only':'(k,s,Phi_inner_tail)',
            'two_phi':'(k,s,Phi_C,Phi_inner_tail)',
            'all_local':'both Phi tables, actual inner bits, and complete raw source/target'},
        collision_summaries=collisions,
        actual_kernel_collision=actual_witnesses,
        actual_fifth_pair_birth_collision=birth_witnesses,
        same_width_canonical_collision=constructed,
        same_width_collision_kernel_reachability_asserted=False,
        same_width_divergences_in_the_two_sampled_kernel_traces=0,
        deterministic_time_closure_of_recorded_summary_disproved=True,
        spatial_boundary_sufficiency_disproved=False,
        graph_horizon_five_pair_conjecture_resolved=False,
        ordinary_lychrel_construction_asserted=False,
        records=rows,sources={str(SCRIPT.relative_to(ROOT)):hashlib.sha256(SCRIPT.read_bytes()).hexdigest()})
    REPORT.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(maps=482,cuts=30246,phi_types=len(all_inventory),
        full_local_next_symbol_collision_groups=5,same_width_values=[x['source_value_decimal'] for x in constructed])))

if __name__=='__main__':main()
