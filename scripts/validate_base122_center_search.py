"""Reconstruct finite censuses, independently count sources, and replay witnesses."""
from hashlib import sha256
from concurrent.futures import ThreadPoolExecutor
import gzip,json
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
CHECKPOINT='results/boundary_checkpoint_verification.json'
CHECKPOINT_SHA='3015e952fde13693880779869aa6381cdb5f0268879d6986c647f6eff1a4a2bf'
CERTIFICATE='results/base122_center_search_certificate.json.gz'
FILES={CHECKPOINT,'lychrelf/base122_center_search.py','scripts/base122_center_search_census.cpp',
       'scripts/certify_base122_center_search.py','scripts/validate_base122_center_search.py',
       'scripts/probe_base122_center_search.py','tests/test_base122_center_search.py',
       'docs/base122-center-search.md','docs/base122-center-return-residues.md',
       'docs/compatible-higher-periods.md','scripts/validate_binary_guarded_returns.py',
       'scripts/validate_binary_flexible_returns.py','results/base122_center_search_solver_probe.json',
       'results/base122_center_search_solver_queries.json.gz','results/base122_center_search_witness.json',
       'results/compatible_higher_periods_certificate.json.gz'}


def digest(path):return sha256(Path(path).read_bytes()).hexdigest()


def sum_distribution(count):
    """Coefficients of (1+x+...+x^242)^count, using cumulative sums."""
    row=[1]
    for _ in range(count):
        following=[];window=0
        for i in range(len(row)+242):
            if i<len(row):window+=row[i]
            if 0<=i-243<len(row):window-=row[i-243]
            following.append(window)
        row=following
    return row


def source_count(width,modulus):
    pairs=width//2
    if width%2==0:
        return sum(count for s,count in enumerate(sum_distribution(pairs)) if (s-95)%modulus==0)
    positive=sum_distribution((pairs+1)//2);negative=sum_distribution(pairs//2)
    total=0;middle_sign=(-1)**pairs;period=123*modulus;inverse=pow(modulus,-1,123)
    for middle in range(122):
        for a,count_a in enumerate(positive):
            # Negative-position pair sum v must satisfy two independent congruences.
            r=(95-middle-a)%modulus;q=(a+middle_sign*middle-112)%123
            first=r+modulus*((q-r)*inverse%123)
            for v in range(first,len(negative),period):total+=count_a*negative[v]
    return total


def digits(value,width):
    out=[]
    for _ in range(width):value,d=divmod(value,122);out.append(d)
    assert value==0
    return out


def integer_step(value,width):
    """Whole integer arithmetic, independent of both C++ column schedules."""
    word=digits(value,width);power=122**width
    rev=sum(d*122**i for i,d in enumerate(reversed(word)))
    h=value+rev+1-power
    if h<0 or h>=power:return None
    hrev=sum(d*122**i for i,d in enumerate(reversed(digits(h,width))))
    return 113*power-1-h-hrev,width+1


def integer_radial(value,width):
    word=digits(value,width)
    return [word[i]+word[-1-i] for i in range(width//2)],word[width//2] if width%2 else None


def realize(pairs,middle):
    word=[min(s,121) for s in pairs]+([] if middle is None or middle==-1 else [middle])+[max(s-121,0) for s in reversed(pairs)]
    return sum(d*122**i for i,d in enumerate(word)),len(word)


def check_census(rows):
    assert len(rows)==10
    assert [r['width'] for r in rows]==list(range(10))
    expected_maxima=[4,3,130,129,166,165,262,286,245,279]
    for row,best in zip(rows,expected_maxima):
        width=row['width'];modulus=1 if width<8 else 121
        assert row['engine']==0 and row['modulus']==modulus and row['cap']==1024
        assert row['sources']==source_count(width,modulus)
        assert row['survivors']==0 and row['maximum_successes']==best
        histogram=row['failure_times']
        assert len(histogram)==1025 and all(type(x) is int and x>=0 for x in histogram)
        assert sum(histogram)==row['sources'] and max(i for i,x in enumerate(histogram) if x)==best
        value,n=realize(row['witness_pairs'],row['witness_middle'])
        assert n==width and value%modulus==95%modulus
        if width%2:assert value%123==112
        for _ in range(best):
            following=integer_step(value,n);assert following is not None
            value,n=following
        assert integer_step(value,n) is None
    return sum(r['sources'] for r in rows)


def check_solver_records(records,queries):
    assert len(records)==len(queries)==18
    witnessed=[]
    for record,query in zip(records,queries):
        assert digest_text(query)==record['query_digest'] and len(query.encode())==record['query_bytes']
        assert record['status'] in ('sat','unsat','unknown')
        assert record['unsat_independently_certified'] is False
        if record['status']!='sat':assert record['sat_model_replayed'] is False;continue
        assert record['sat_model_replayed'] is True
        word=record['center_digits_least_first'];width=record['width']
        assert len(word)==width and all(type(d) is int and 0<=d<122 for d in word)
        value=sum(d*122**i for i,d in enumerate(word));initial=integer_radial(value,width)
        current=value,width
        for _ in range(record['successful_maps_required']):
            current=integer_step(*current);assert current is not None
        pairs,middle=integer_radial(*current)
        half=record['half_blocks'];blocks=record['blocks'];S=[199,109,129,116,43,133,113,126]
        prefix=S*(blocks//2)+S[:4]*(blocks%2) if half else S*blocks
        assert pairs[:len(prefix)]==prefix
        target=pairs[len(prefix):],middle
        if half and blocks%2:target=[242-s for s in target[0]],None if middle is None else 121-middle
        assert [target[0],target[1]]==record['target_radial']
        assert not record['fixed_center'] or target==initial
        witnessed.append({'width':width,'source_radial':initial,'target_radial':target})
    assert len(witnessed)==1 and witnessed[0]['width']==12
    return witnessed


def digest_text(text):return sha256(text.encode()).hexdigest()


def reconstruct(rows,engine=1):
    with tempfile.TemporaryDirectory(prefix='base122_center_checker_') as temporary:
        executable=Path(temporary)/'census'
        subprocess.run(['g++','-O3','-std=c++17',str(ROOT/'scripts/base122_center_search_census.cpp'),'-o',str(executable)],check=True)
        def check_row(row):
            output=subprocess.check_output([str(executable),str(row['width']),str(row['modulus']),str(row['cap']),str(engine)])
            replay=json.loads(output);replay['engine']=0
            assert replay==row,('complete census differs',row['width'])
        with ThreadPoolExecutor(max_workers=4) as pool:list(pool.map(check_row,rows))


def check_half_padding(records):
    P=(199,109,129,116)
    expected=[]
    for branch in (0,1):
        layers=[[(1,1,0,branch,9+branch)]]
        for symbol in P:
            following=set()
            for a,d,e,f,k in layers[-1]:
                for A,D,E,F in product((0,1),repeat=4):
                    u=symbol+a-122*A;v=symbol+D-122*d
                    low=u+v+e-122*E;high=u+v+F-122*f
                    if all(0<=digit<122 for digit in (u,v,low,high)) and low+k==242-symbol:
                        following.add((A,D,E,F,high))
            layers.append(sorted(following))
        assert layers[-1]==([] if branch==0 else [(0,0,1,0,111),(0,0,1,1,112)])
        expected.append([[list(q) for q in layer] for layer in layers])
    assert records==expected
    frozen=json.loads(gzip.decompress((ROOT/'results/compatible_higher_periods_certificate.json.gz').read_bytes()))
    inherited=[row['layers'][:5] for row in frozen['complete_center_boundary_layers']
               if row['kind']=='tail' and row['phase']==0]
    assert expected==inherited


def validate(data,bindings=True,rebuild=True):
    if bindings:
        assert digest(ROOT/CHECKPOINT)==data['checkpoint_sha256']==CHECKPOINT_SHA and data['checkpoint']==CHECKPOINT
        assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==data['preserved_non_overview_bindings']==3122
        assert set(data['source_hashes'])==FILES
        for name,expected in data['source_hashes'].items():assert digest(ROOT/name)==expected,name
    assert data['schema']=='base122-center-search-v1'
    assert data['solver_unsat_used_as_proof'] is False and data['infinite_seed_found'] is False
    assert data['all_mixed_half_block_cycles_excluded_through_width']==7
    assert data['nonmultiple_of_ten_half_block_cycles_excluded_through_width']==9
    check_half_padding(data['half_padding_layers'])
    count=check_census(data['census'])
    diagnostics=json.loads((ROOT/'results/base122_center_search_solver_probe.json').read_text())
    queries=json.loads(gzip.decompress((ROOT/'results/base122_center_search_solver_queries.json.gz').read_bytes()))
    witnessed=check_solver_records(diagnostics['records'],queries)
    witness=json.loads((ROOT/'results/base122_center_search_witness.json').read_text())
    sat=next(record for record in diagnostics['records'] if record['status']=='sat')
    assert witness['center_digits_least_first']==sat['center_digits_least_first']
    assert witness['source_integer']==sum(d*122**i for i,d in enumerate(sat['center_digits_least_first']))
    current=(witness['source_integer'],witness['width'])
    assert integer_radial(*current)==(witness['source_radial'][0],witness['source_radial'][1])
    assert len(witness['literal_eight_map_trace'])==8
    for time,row in enumerate(witness['literal_eight_map_trace']):
        assert row['time']==time and tuple(row['source'])==current
        current=integer_step(*current)
        assert current is not None and tuple(row['target'])==current
    assert witness['target_radial']==sat['target_radial']
    assert integer_radial(witness['canonical_target_integer'],witness['width'])==(witness['target_radial'][0],witness['target_radial'][1])
    for value,lifetime in ((witness['source_integer'],98),(witness['canonical_target_integer'],30)):
        current=value,witness['width']
        for _ in range(lifetime):current=integer_step(*current);assert current is not None
        assert integer_step(*current) is None
    assert witness['source_successful_lifetime']==98 and witness['target_successful_lifetime']==30
    if rebuild:reconstruct(data['census'])
    return {'status':'base122_center_search_verified','census_sources':count,'census_rows':10,
            'complete_second_column_replay':rebuild,'independent_generating_function_counts':True,
            'maximal_lifetime_witnesses_integer_replayed':10,'sat_edges_integer_replayed':len(witnessed),
            'all_mixed_half_block_cycles_excluded_through_width':7,
            'nonmultiple_of_ten_half_block_cycles_excluded_through_width':9,
            'solver_unsat_used_as_proof':False,'infinite_seed_found':False,
            'column_schedules_distinct_but_enumeration_shared':True}


def main():
    data=json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()));report=validate(data)
    report.update(certificate=CERTIFICATE,certificate_sha256=digest(ROOT/CERTIFICATE),
                  checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,preserved_non_overview_bindings=3122)
    (ROOT/'results/base122_center_search_validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__':main()
