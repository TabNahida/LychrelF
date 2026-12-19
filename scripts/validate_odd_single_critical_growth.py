"""Independently replay all short-width horizons for the all-width growth proof."""
from hashlib import sha256
from pathlib import Path
import gzip
import json
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.validate_odd_single_critical_depth import independent_root
from scripts.validate_odd_finite_entry import CenterAudit, clear_audit_caches
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT='results/periodic_checkpoint_verification.json'
CHECKPOINT_SHA='d0b5b6106baafa716a9a7840fa93463c2beb4ae2879e1a311f6d18bdb4b8a68f'
CERTIFICATE='results/odd_single_critical_growth_certificate.json.gz'
REPORT='results/odd_single_critical_growth_validation.json'
BASES=(447,735,767,1007,1047,1511,1535,1671,1695,1911,3071)
PREREQUISITES=('odd_single_critical_depth','odd_interval_centers','odd_late_center_words')
BOUND_FILES={CHECKPOINT,
    'lychrelf/odd_single_critical_growth.py','scripts/certify_odd_single_critical_growth.py',
    'scripts/validate_odd_single_critical_growth.py','tests/test_odd_single_critical_growth.py',
    'docs/odd-single-critical-growth.md',
    'lychrelf/auxiliary_stationary_rays.py','lychrelf/critical_odd_growth.py',
    'lychrelf/odd_auxiliary_growth.py',
    'scripts/validate_odd_single_critical_depth.py','scripts/validate_odd_finite_entry.py',
    'scripts/validate_odd_repeated_preimage_strips.py','scripts/validate_critical_odd_growth.py',
    'scripts/validate_binary_guarded_returns.py','scripts/validate_binary_flexible_returns.py',
    'docs/odd-single-critical-depth.md','docs/odd-interval-centers.md',
    'docs/odd-late-center-words.md','docs/odd-finite-entry.md',
    'docs/auxiliary-stationary-rays.md',
    *(f'results/{name}_{suffix}' for name in PREREQUISITES
      for suffix in ('certificate.json.gz','validation.json'))}


def check_scope(data):
    expected={
        'schema':'odd-single-critical-growth-v1',
        'base_scope':'stationary-positive odd b>=51 with q=1 and v2(b+5)=2',
        'all_initial_widths':True,
        'minimum_initial_width_for_any_S_occurrence':'2*L',
        'minimum_width_attained_at_time_zero':True,
        'conditional_first_entry_bound':3,
        'first_entry_bound_width_scope':'n>=2*L',
        'S_departure_followed_by_return_excluded':True,
        'complete_four_edge_chain_forces_last_predecessor_S':True,
        'depth_theorem':'S-depth d>=1 implies n>=2*L+(2*L-3)*(d-1)',
        'depth_bound':'max(0,1+floor((n-2*L)/(2*L-3)))',
        'mixed_positive_S_block_growth_cycles_excluded':True,
        'sharp_entry_bound_in_infinite_dyadic_subfamily':True,
        'sharp_entry_subfamily_exponents':'k=360*j+9, j>=0',
        'time_three_at_width_2L_in_every_base_asserted':False,
        'depth_bound_claimed_sharp':False,
        'all_trajectories_enter_S_asserted':False,
        'two_critical_sites_asserted':False,
        'other_valuations_asserted':False,
        'arbitrary_Q_termination_asserted':False,
        'ordinary_lychrel_existence_asserted':False,
        'unbounded_implication_is_written_proof':True}
    for key,value in expected.items():
        assert key in data and type(data[key]) is type(value) and data[key]==value,key


def verify_horizon(record,base,pattern,maps):
    length=len(pattern)
    assert record['maps']==maps and record['source_width']==2*length-1
    audit=CenterAudit(base)
    ids,_=audit.import_nodes(record['nodes'])
    roots=record['roots']
    assert len(roots)==maps+1
    assert all(type(i) is int and 0<=i<len(ids) for i in roots)
    width=2*length-1+maps
    target=1
    if width%2:
        target=audit.intern((digit,target) for digit in range(base))
    for _ in range(width//2-length):
        target=audit.intern((symbol,target) for symbol in range(2*base-1))
    for symbol in reversed(pattern):
        target=audit.intern(((symbol,target),))
    assert target==ids[roots[0]]
    counts=[audit.cardinality(target)]
    for j,root in enumerate(roots[1:],1):
        target=audit.pullback(target,width-j)
        assert target==ids[root],(base,maps,j)
        counts.append(audit.cardinality(target))
    assert target==0 and counts==record['word_counts']
    result={'maps':maps,'source_width':2*length-1,'exact_source_count':0,
            'certificate_nodes':len(record['nodes'])}
    clear_audit_caches()
    return result


def verify_control(record,base):
    assert record['base']==base
    states,pattern=independent_root(base)
    assert base>=51 and (base+5)%8==4
    sites=[i for i,(a,d,k) in enumerate(states) if a==d and k==base//2]
    assert sites==[record['critical_phase']]
    assert pattern==record['stationary_word'] and len(pattern)==record['pair_count']
    assert pattern[-1]==base//2 and pattern[-1]%2==1
    assert len(record['horizons'])==4
    return {'base':base,'pair_count':len(pattern),
            'horizons':[verify_horizon(row,base,pattern,t)
                        for t,row in enumerate(record['horizons'],1)]}


def verify_data(data):
    sys.setrecursionlimit(max(sys.getrecursionlimit(),10000))
    check_scope(data)
    assert [row['base'] for row in data['controls']]==list(BASES)
    controls=[verify_control(row,base) for row,base in zip(data['controls'],BASES)]
    return {'whole_root_control_bases':len(controls),
            'exact_short_width_horizons':sum(len(row['horizons']) for row in controls),
            'finite_pullbacks':sum(h['maps'] for row in controls for h in row['horizons']),
            'certificate_nodes':sum(h['certificate_nodes'] for row in controls for h in row['horizons']),
            'all_exact_short_width_sources_empty':True,
            'imports_new_producer_arithmetic':False,
            'unbounded_implication_verified_by_finite_census':False,
            'controls':controls}


def check_bindings(data):
    digest=lambda name:sha256((ROOT/name).read_bytes()).hexdigest()
    assert data['checkpoint']==CHECKPOINT and data['checkpoint_sha256']==CHECKPOINT_SHA
    assert digest(CHECKPOINT)==CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings']==3544
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==3544
    assert set(data['source_hashes'])==BOUND_FILES
    for name,expected in data['source_hashes'].items():assert digest(name)==expected,name
    for package in PREREQUISITES:
        report=json.loads((ROOT/f'results/{package}_validation.json').read_text())
        assert report['status']==package+'_independently_verified'
        certificate=f'results/{package}_certificate.json.gz'
        assert report['certificate']==certificate and report['certificate_sha256']==digest(certificate)


def main():
    raw=(ROOT/CERTIFICATE).read_bytes()
    data=json.loads(gzip.decompress(raw))
    check_bindings(data)
    metrics=verify_data(data)
    report={'status':'odd_single_critical_growth_independently_verified',
            'certificate':CERTIFICATE,'certificate_sha256':sha256(raw).hexdigest(),
            'checkpoint':CHECKPOINT,'checkpoint_sha256':CHECKPOINT_SHA,
            'preserved_non_overview_bindings':3544,**metrics,
            **{key:value for key,value in data.items()
               if key not in ('source_hashes','controls','checkpoint','checkpoint_sha256',
                              'preserved_non_overview_bindings')}}
    (ROOT/REPORT).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({key:value for key,value in report.items() if key!='controls'}))


if __name__=='__main__':main()
