#!/usr/bin/env python3
"""Record even-base Q/F padding theorems and explicitly bounded searches."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.even_auxiliary_growth import (
    classify,construct_ray,two_branch_constants,two_branch_controls,critical_head_constants,
    critical_controls,stationary_central_mismatch,verify_growth_rows,failure_witness,
    nineteen_obstruction_counterexample,
)
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT='results/auxiliary_checkpoint_verification.json'
CHECKPOINT_SHA='659f70e8a32e23fd2cd4cdf484853e726942db2f8413aa9f71354f9c306be8c1'
FILES=[CHECKPOINT,'docs/even-auxiliary-growth.md','lychrelf/even_auxiliary_growth.py',
       'scripts/even_auxiliary_growth.cpp','scripts/even_auxiliary_critical_growth.cpp',
       'scripts/even_auxiliary_lifetime.cpp','scripts/certify_even_auxiliary_growth.py',
       'tests/test_even_auxiliary_growth.py','scripts/validate_even_auxiliary_growth.py',
       'tests/test_even_auxiliary_growth_validation.py','lychrelf/auxiliary_even_stationarity.py',
       'scripts/validate_binary_guarded_returns.py','scripts/validate_binary_flexible_returns.py']
Q_SCOPES={4:8,12:10,14:10,24:8,34:8}
F_SCOPES={6:8,122:6}


def fresh_censuses():
    result={'Q_growth':[],'F_growth':[],'lifetimes':[]}
    with tempfile.TemporaryDirectory(prefix='even-auxiliary-growth-') as directory:
        executables={}
        for stem in ('even_auxiliary_growth','even_auxiliary_critical_growth','even_auxiliary_lifetime'):
            executable=str(Path(directory)/stem)
            subprocess.run(['g++','-O3','-std=c++17',str(ROOT/'scripts'/f'{stem}.cpp'),'-o',executable],check=True)
            executables[stem]=executable
        for key,stem,scopes in (('Q_growth','even_auxiliary_growth',Q_SCOPES),
                                ('F_growth','even_auxiliary_critical_growth',F_SCOPES)):
            for base,maximum in scopes.items():
                pattern=construct_ray(base)['period'] if key=='Q_growth' else [base-1]
                output=subprocess.check_output([executables[stem],str(base),str(maximum),'3','0',','.join(map(str,pattern))],text=True)
                result[key].extend(json.loads(line) for line in output.splitlines())
        for base in (122,140):
            output=subprocess.check_output([executables['even_auxiliary_lifetime'],str(base),'4','1024'],text=True)
            result['lifetimes'].extend(json.loads(line) for line in output.splitlines())
    return result


def check_scopes(inputs):
    for key,scopes in (('Q_growth',Q_SCOPES),('F_growth',F_SCOPES)):
        expected=[(b,w) for b,maximum in scopes.items() for w in range(maximum+1)]
        assert [(r['base'],r['width']) for r in inputs[key]]==expected
        assert all(r['maximum_blocks']==3 for r in inputs[key])
    assert [(r['base'],r['width']) for r in inputs['lifetimes']]==[(b,w) for b in (122,140) for w in range(5)]
    for row in inputs['lifetimes']:
        b,w=row['base'],row['width']
        assert row['count']==(2*b-1)**(w//2)*(b if w%2 else 1)
        assert row['cap']==1024 and 0<=row['capped']<=row['count']
        assert 0<=row['longest']<=row['cap']
        assert (row['capped']>0)==(row['longest']==row['cap'])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input-results',type=Path)
    args=parser.parse_args()
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==1169
    inputs=json.loads(args.input_results.read_text()) if args.input_results else fresh_censuses()
    check_scopes(inputs)
    roots=[two_branch_constants(b) for b in range(4,151,2) if classify(b)['outcome']=='root_cycle']
    critical_heads=[critical_head_constants(b) for b in (6,122,140)]
    q_graphs=verify_growth_rows(inputs['Q_growth'],{b:construct_ray(b)['period'] for b in Q_SCOPES})
    f_graphs=verify_growth_rows(inputs['F_growth'],{b:[b-1] for b in F_SCOPES},operation='F')
    assert all(not row['cycle_detected'] for row in q_graphs['rows'] if row['base']!=4)
    assert all(not row['cycle_detected'] for row in f_graphs['rows'])
    data={'schema':'even-auxiliary-growth-v1','checkpoint':CHECKPOINT,'checkpoint_sha256':CHECKPOINT_SHA,
          'preserved_non_overview_bindings':1169,
          'source_hashes':{p:sha256((ROOT/p).read_bytes()).hexdigest() for p in FILES},
          'root_two_branch_constants':roots,'root_two_branch_controls':two_branch_controls(roots),
          'stationary_central_mismatches':[stationary_central_mismatch(r['base']) for r in roots],
          'nineteen_obstruction_counterexample':nineteen_obstruction_counterexample(),
          'critical_head_constants':critical_heads,'critical_controls':critical_controls(critical_heads),
          'census_inputs':inputs,'Q_growth_graphs':q_graphs,'F_growth_graphs':f_graphs,
          'continued_failure_witnesses':[failure_witness(122,23,2),failure_witness(140,2250,3)],
          'all_even_root_returns_two_branch_padding_proved':True,
          'completely_stationary_selected_root_ray_only_base_four':True,
          'eventually_periodic_pure_repdigit_family_only_base_four':True,
          'critical_F_padding_has_identical_source_domains':True,
          'new_infinite_Q_seed_outside_base_four_proved':False,
          'arbitrary_Q_orbit_termination_asserted':False,'all_S_growth_cycles_outside_base_four_excluded':False,
          'cap_survivors_asserted_infinite':False,'ordinary_lychrel_existence_asserted':False,
          'second_independent_census_of_nonedges':False,'finite_search_used_as_unbounded_proof':False}
    path=ROOT/'results/even_auxiliary_growth_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(data,indent=2)+'\n').encode(),mtime=0))
    print(json.dumps({'certificate':str(path.relative_to(ROOT)),'sha256':sha256(path.read_bytes()).hexdigest(),
                      'Q_growth_inputs':q_graphs['inputs'],'F_growth_inputs':f_graphs['inputs'],
                      'root_padding_controls':data['root_two_branch_controls']['total'],
                      'new_infinite_Q_seed_outside_base_four_proved':False}))


if __name__=='__main__':main()
