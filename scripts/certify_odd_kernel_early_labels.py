"""Complete early-event K3 screens using necessary sparse parameter sets.

Every evaluated trajectory uses the older whole-integer Q implementation.
The sparse-label theorem covers every omitted label; none is sampled.
Only the stated early horizons are certified, not graph return horizons.
"""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import q_step, radial_prefix
from lychrelf.odd_kernel_early_labels import early_labels


def screen(base, horizon):
    m = (base-1)//2
    failure_set = set(early_labels(base,horizon,'failure'))
    head_set = set(early_labels(base,horizon,'head'))
    union = sorted(failure_set | head_set)
    failures, heads, maps = [], [], 0
    for label in union:
        state = (2*label*(base+1)+1,3)
        first_head = None
        for step in range(1,horizon+1):
            image = q_step(*state,base)
            maps += 1
            if image is None:
                assert label in failure_set
                failures.append({'T':str(label), 'first_undefined_map':step})
                break
            state = image
            if first_head is None and radial_prefix(*state,base,1) == [base-3]:
                assert label in head_set
                first_head = step
                heads.append({'T':str(label), 'first_head_time':step})
    fixed = None
    if m % 3:
        residue = -pow(3,-1,m) % m
        label = residue if residue % 2 else residue+m
        state = (2*label*(base+1)+1,3)
        failed = head = None
        for step in range(1,horizon+1):
            image = q_step(*state,base)
            if image is None:
                failed = step
                break
            state = image
            if head is None and radial_prefix(*state,base,1) == [base-3]:
                head = step
        survival_bound = 7*(1 << (horizon-2))-3
        head_bound = 7*(1 << (horizon-1))
        if m > survival_bound:
            assert failed is None
        if m > head_bound:
            assert head is None
        fixed = {'T':str(label), 'first_failure_within_horizon':failed,
                 'first_head_within_horizon':head,
                 'uniform_survival_size_condition':m>survival_bound,
                 'uniform_no_head_size_condition':m>head_bound}
    return {
        'base':str(base), 'm':str(m), 'horizon':horizon,
        'total_legal_K3_labels':str(m),
        'failure_candidates':len(failure_set), 'head_candidates':len(head_set),
        'distinct_labels_evaluated':len(union),
        'literal_map_attempts':maps,
        'exact_early_failures':failures, 'exact_early_head_acquisitions':heads,
        'all_other_labels_have_neither_event':True,
        'certified_surviving_labels':str(m-len(failures)),
        'certified_labels_without_head_acquisition':str(m-len(heads)),
        'fixed_arithmetic_label_control':fixed,
    }


def main():
    ms = (9,17,73,257,1105,1145,1345,1481,1753,
          8*10**6+9,8*10**18+17,8*10**30+1,8*10**30+9,8*10**30+17)
    rows = [screen(2*m+1,12) for m in ms]
    sources = ('lychrelf/odd_kernel_early_labels.py',
               'lychrelf/auxiliary_stationary_rays.py',
               'scripts/certify_odd_kernel_early_labels.py')
    result = {
        'status':'complete_sparse_early_event_screens_certified',
        'sources':{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
        'rows':rows,
        'candidate_theorem_required':True,
        'candidate_membership_claimed_sufficient':False,
        'omitted_labels_randomly_sampled':False,
        'stationary_root_existence_checked_for_large_bases':False,
        'head_means_numeric_sum_base_minus_three':True,
        'return_horizons_checked':False,
        'arbitrary_Q_termination_asserted':False,
    }
    (ROOT/'results/odd_kernel_early_label_screens.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'], 'bases':len(rows),
                      'rows':[{k:r[k] for k in ('base','distinct_labels_evaluated')} |
                              {'failures':len(r['exact_early_failures']),
                               'heads':len(r['exact_early_head_acquisitions'])} for r in rows]}))


if __name__ == '__main__':
    main()
