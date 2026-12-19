"""Even-base Q growth experiments and all-width padding refinements.

Root padding, a fully stationary radial orbit, a bounded growth graph, and
an infinite finite-seed orbit are different conclusions throughout.
"""
from .auxiliary_even_stationarity import classify, construct_ray, root_padding_constants


def reverse(value,width,base):
    assert type(value) is int and type(width) is int and width>=0 and 0<=value<base**width
    answer=0
    for _ in range(width):
        value,digit=divmod(value,base);answer=base*answer+digit
    return answer


def q(value,width,base):
    first=value+reverse(value,width,base)
    return None if first>=base**width else (first+reverse(first,width,base)+1,width+1)


def critical(value,width,base):
    """F: overflow in the first sum, none in the normalized second sum."""
    power=base**width;first=value+reverse(value,width,base)
    if first<power:return None
    h=first-power;second=h+reverse(h,width,base)+1
    return None if second>=power else ((base-1)*power+second,width+1)


def pad(pattern,center,width,base,endpoint=0):
    total_width=width+2*len(pattern);value=center*base**len(pattern)
    for i,symbol in enumerate(pattern):
        low=min(symbol,base-1) if endpoint==0 else max(0,symbol-base+1)
        value+=low*base**i+(symbol-low)*base**(total_width-1-i)
    return value,total_width


def prefix(value,width,pairs,base):
    assert pairs*2<=width
    return tuple(value//base**i%base+value//base**(width-1-i)%base for i in range(pairs))


def decode(code,width,base):
    pattern=[]
    for _ in range(width//2):
        code,symbol=divmod(code,2*base-1);pattern.append(symbol)
    assert 0<=code<(base if width%2 else 1)
    return pad(pattern,code,width%2,base)


def encode(value,width,base):
    out=0;place=1
    for symbol in prefix(value,width,width//2,base):
        out+=place*symbol;place*=2*base-1
    if width%2:out+=place*(value//base**(width//2)%base)
    return out


def two_branch_constants(base):
    pattern=tuple(construct_ray(base)['period'])
    assert classify(base)['outcome']=='root_cycle'
    result=root_padding_constants(base,pattern)
    length=len(pattern);power=base**length
    assert pattern[-1]==base//2 and result['V']%base==base//2
    assert result['D']//base**(length-1)<=base//2
    assert result['D']+base**(length-1)<power
    for overflow in (0,1):
        assert reverse(result['V']+overflow,length,base)==reverse(result['V'],length,base)+overflow*base**(length-1)
        low=result['D']+overflow*base**(length-1)
        assert prefix(low+base**(length+1)*result['J'],2*length+1,length,base)==pattern[:-1]+(pattern[-1]+overflow,)
    result.update(last_pair=base//2,outer_Q_always_defined=True,
                  unchanged_output_padding_iff_inner_Q_defined=True,
                  source_domain_equivalence_asserted=False,
                  outer_overflow_branch_classified=True)
    return result


def two_branch_controls(records):
    rows=[]
    for record in records:
        b=record['base'];pattern=tuple(record['pattern']);length=len(pattern);counts=[0,0]
        for width in range(3):
            centers=[0] if width==0 else list(range(b)) if width==1 else [decode(i,2,b)[0] for i in range(2*b-1)]
            for center in centers:
                overflow,h=divmod(center+reverse(center,width,b),b**width)
                for endpoint in (0,1):
                    output=q(*pad(pattern,center,width,b,endpoint),b)
                    assert output is not None
                    assert prefix(*output,length,b)==pattern[:-1]+(pattern[-1]+overflow,)
                    actual=output[0]//b**length%b**(width+1)
                    assert actual==h+reverse(h,width,b)+1+overflow*b**width
                    counts[overflow]+=1
        rows.append({'base':b,'nonoverflow':counts[0],'overflow':counts[1],'controls':sum(counts)})
    return {'center_widths':[0,1,2],'endpoint_splits':2,'rows':rows,'total':sum(r['controls'] for r in rows)}


def critical_head_constants(base):
    ray=construct_ray(base)
    assert ray['kind']=='critical_tail_escape' and base>=4
    pattern=tuple(ray['prefix']);length=len(pattern);power=base**length
    u=sum(s*base**i for i,s in enumerate(pattern))
    v=sum(s*base**i for i,s in enumerate(pattern[::-1]))
    assert 0<=u<power and 0<=v+1<power
    d=u+reverse(v+1,length,base)+1-power
    j,mu=divmod(v+1+reverse(u,length,base),base)
    assert 0<=d<power and mu==base-1
    assert prefix(d+base**(length+1)*j,2*length+1,length,base)==pattern
    return {'base':base,'pattern':pattern,'pair_count':length,'U':u,'V':v,'D':d,'J':j,
            'required_terminal_state':[0,1,1,0,base-1],
            'identity':'Q(A[c])=A[F(c)] on the F domain',
            'F_first_sum_requires_overflow':True,'F_second_sum_requires_nonoverflow':True}


def critical_controls(records):
    identity=padding=failures=0
    for row in records:
        b=row['base'];pattern=tuple(row['pattern']);cut=len(pattern)
        for width in range(3):
            count=(2*b-1)**(width//2)*(b if width%2 else 1)
            for code in range(count):
                center,_=decode(code,width,b);f=critical(center,width,b)
                outer=critical(*pad((b-1,),center,width,b),b)
                assert (f is None)==(outer is None)
                if f is None:
                    failures+=1;continue
                assert prefix(*outer,1,b)==(b-1,)
                assert (outer[0]//b%b**f[1],f[1])==f;padding+=1
                wrapped=q(*pad(pattern,center,width,b),b)
                assert wrapped is not None and prefix(*wrapped,cut,b)==pattern
                assert (wrapped[0]//b**cut%b**f[1],f[1])==f;identity+=1
    return {'literal_Q_head_F_controls':identity,'literal_F_padding_controls':padding,
            'F_domain_failures_equivalent_under_padding':failures,'center_widths':[0,1,2]}


def stationary_central_mismatch(base):
    decision=classify(base)
    assert decision['outcome']=='root_cycle'
    pattern=construct_ray(base)['period']
    result=q(*q(0,0,base),base)
    radial=prefix(*result,1,base)[0]
    if base==4:
        assert pattern==[2] and radial==2
    else:
        assert base>=6 and pattern[0]==base-3 and base!=8 and radial==5!=pattern[0]
    return {'base':base,'padding_first_pair':pattern[0],'two_maps_from_empty':result,
            'new_pair_from_empty':radial,'fully_stationary_orbit_obstructed':base!=4}


def nineteen_obstruction_counterexample():
    """A seven-digit base-34 source acquires an eight-digit stationary block."""
    base=34;pattern=tuple(construct_ray(base)['period'])
    source=pad((15,20,42),8,1,base)
    first=q(*source,base);second=q(*first,base)
    assert source[1]==7 and first[1]==8 and second[1]==9
    assert prefix(*first,4,base)==prefix(*second,4,base)==pattern
    assert second[0]//base**4%base==1
    return {'base':base,'source_pair_sums':[15,20,42],'source_middle_digit':8,
            'source':source,'first_Q':first,'second_Q':second,'padding':pattern,
            'nineteen_source_width_bound_transfers_to_this_base':False}


def verify_growth_rows(rows,patterns,operation='Q'):
    reports=[];total=0
    function=q if operation=='Q' else critical
    for row in rows:
        b,w=row['base'],row['width'];pattern=tuple(patterns[b]);length=len(pattern)
        count=(2*b-1)**(w//2)*(b if w%2 else 1)
        assert row['centers']==count and row['period_pairs']==length
        assert len(row['failures'])==2*length*row['maximum_blocks']
        assert all(n>=0 for n in row['failures'])
        assert [r['blocks'] for r in row['returns']]==list(range(1,row['maximum_blocks']+1))
        adjacency={};counts=[]
        for ret in row['returns']:
            blocks=ret['blocks'];steps=2*length*blocks
            assert ret['survivors']==count-sum(row['failures'][:steps])
            assert len(ret['edges'])==len({a for a,_ in ret['edges']})
            for source,target in ret['edges']:
                value,width=decode(source,w,b)
                for _ in range(steps):
                    state=function(value,width,b);assert state is not None
                    value,width=state
                assert prefix(value,width,length*blocks,b)==pattern*blocks
                residual=value//b**(length*blocks)%b**w
                assert encode(residual,w,b)==target
                adjacency.setdefault(source,[]).append((target,blocks))
            counts.append(len(ret['edges']))
        active=set();ranks={};cyclic=set()
        def rank(node):
            if node in active:cyclic.add(node);return 0
            if node in ranks:return ranks[node]
            active.add(node)
            value=max([0]+[weight+rank(target) for target,weight in adjacency.get(node,[])])
            active.remove(node);ranks[node]=value;return value
        maximum=max([0]+[rank(source) for source in adjacency])
        reports.append({'base':b,'width':w,'centers':count,'edge_counts':counts,
                        'cycle_detected':bool(cyclic),'cycle_witness_nodes':sorted(cyclic),
                        'maximum_path_block_weight':None if cyclic else maximum})
        total+=count
    return {'map':operation,'inputs':total,'rows':reports,'all_reported_edges_replayed':True,
            'second_independent_census_of_nonedges':False,
            'finite_absence_used_as_all_width_exclusion':False}


def failure_witness(base,code,width,maximum=2000):
    value,n=decode(code,width,base);initial=value;successful=0
    while successful<maximum:
        result=q(value,n,base)
        if result is None:break
        value,n=result;successful+=1
    assert successful<maximum
    return {'base':base,'initial_radial_code':code,'initial_value':initial,'initial_width':width,
            'successful_maps':successful,'failure_width':n,'continuation_cap':maximum,
            'cap_reached':False,'failure_condition':'first sum is at least base**width'}
