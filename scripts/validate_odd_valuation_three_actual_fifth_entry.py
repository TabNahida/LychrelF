"""Rebuild the actual fifth-entry word and all literal maps without the producer."""
from hashlib import sha256
from pathlib import Path
import copy
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_five_row_checkpoint_verification.json'
BASELINE_SHA = 'cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439'
CERT = 'results/odd_valuation_three_actual_fifth_entry_certificate.json'
REPORT = 'results/odd_valuation_three_actual_fifth_entry_validation.json'
SCRIPT = 'scripts/validate_odd_valuation_three_actual_fifth_entry.py'
B, M, L = 224691, 112345, 74154


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def commitment(value):
    return sha256(json.dumps(value, separators=(',', ':')).encode()).hexdigest()


def stationary_word():
    state, visited, S, critical = (0,0,1), set(), [], []
    bounds = {(0,0):(0,M), (0,1):(M,2*M-2),
              (1,0):(2,M), (1,1):(M,2*M)}
    while state not in visited:
        visited.add(state)
        c,d,k = state
        if c == d and k == M:
            critical.append(len(S))
        nexts = []
        for D in (0,1):
            p = B*(1+d)-2*k-1+c-2*D
            lower, upper = bounds[d,D]
            if lower <= p <= upper:
                nexts.append((d,D,p))
        assert len(nexts) == 1
        target = nexts[0]
        S.append(B*(1+d)-k-1-target[1])
        state = target
    assert state == (0,0,1) and len(S) == L and critical == [74133]
    return S


def twice_reversed(word, carry):
    result = [0]*len(word)
    for j in range(len(word)):
        total = word[j]+word[len(word)-1-j]+carry
        if total >= B:
            result[j], carry = total-B, 1
        else:
            result[j], carry = total, 0
        assert 0 <= result[j] < B
    return result, carry


def verify(data):
    assert data['base'] == B and data['L'] == L and data['initial_retained_width'] == 2*L
    assert data['actual_first_entry_time'] == 5
    assert data['new_ordinary_lychrel_construction_asserted'] is False
    assert data['shorter_initial_width_excluded_by_this_package'] is False
    assert len(data['literal_states']) == 6 and len(data['literal_maps']) == 5
    S = stationary_word()
    radial = S[:]
    override = data['source_definition']['radial_overrides']
    assert len(override) == 25 and len({j for j,_ in override}) == 25
    assert [j for j,_ in override] == list(range(74129, 74154))
    for j, value in override:
        assert 0 <= value <= 2*B-2 and value != S[j]
        radial[j] = value
    assert commitment(radial) == data['source_definition']['source_radial_sha256']
    low = [s//2 for s in radial]
    high = [s-s//2 for s in radial]
    word = low+high[::-1]
    assert word[-1] == 112344 and len(word) == 2*L
    flags, center_trace, columns = [], [], 0
    for t in range(6):
        record = data['literal_states'][t]
        actual_radial = [word[j]+word[-1-j] for j in range(L)]
        center = word[L:len(word)-L]
        actual = {'time': t, 'retained_width':len(word),
            'digits_low_first_sha256':commitment(word),
            'radial_prefix_sha256':commitment(actual_radial),
            'center_digits_low_first':center,
            'has_S_prefix':actual_radial == S, 'leading_digit':word[-1]}
        assert actual == record
        flags.append(actual_radial == S)
        center_trace.append(center)
        if t == 4:
            P1=S[:]
            P1[74132]-=M
            P1[74133]-=M
            assert actual_radial == P1
        if t < 5:
            first, overflow = twice_reversed(word, 0)
            assert overflow == 0
            second, outgoing = twice_reversed(first, 1)
            expected={'map':t+1, 'source_width':len(word), 'first_overflow':0,
                      'second_overflow':outgoing, 'first_sum_sha256':commitment(first),
                      'digit_addition_columns':2*len(word)}
            assert expected == data['literal_maps'][t]
            columns += 2*len(word)
            word=second+[outgoing]
    assert flags == [False,False,False,False,False,True]
    assert columns == data['literal_addition_digit_columns'] == 1483100
    assert center_trace == data['accepted_local_terminal_stacks'][0]['center_trace']
    return {'literal_maps':5,'full_digit_words':6,'first_entry':5,
            'digit_addition_columns':columns,'source_width':2*L,
            'source_leading_digit':112344,'S_prefix_flags':flags,
            'center_trace':center_trace,
            'reference_method':'Sharp ordinary pending recurrence, distinct from modular decoding.',
            'addition_method':'Direct carry comparison and subtraction, no producer helper imported.'}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    baseline=json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2346
    data=json.loads((ROOT/CERT).read_text())
    for source,value in data['source_sha256'].items():
        assert digest(source) == value, source
    metrics=verify(data)
    negative=[]
    for name,change in (
        ('claimed_ordinary_construction', lambda d:d.__setitem__('new_ordinary_lychrel_construction_asserted',True)),
        ('wrong_source_width',lambda d:d.__setitem__('initial_retained_width',2*L-1)),
        ('changed_source_pair',lambda d:d['source_definition']['radial_overrides'][0].__setitem__(1,7022)),
        ('changed_center_digit',lambda d:d['literal_states'][1]['center_digits_low_first'].__setitem__(0,210161)),
        ('omitted_final_map',lambda d:d['literal_maps'].pop()),
    ):
        changed=copy.deepcopy(data)
        change(changed)
        try:
            verify(changed)
        except AssertionError:
            negative.append(name)
        else:
            raise AssertionError(('accepted mutation',name))
    sources=(BASELINE,SCRIPT,CERT,'docs/odd-valuation-three-actual-fifth-entry.md',
        'docs/odd-valuation-three-exceptional-depth-review.md',
        'results/odd_valuation_three_exceptional_depth_review.json',
        'scripts/validate_binary_guarded_returns.py')
    report={'status':'actual_fifth_entry_full_literal_reconstruction_passed',
        'baseline':BASELINE,'baseline_sha256':BASELINE_SHA,
        'certificate':CERT,'certificate_sha256':digest(CERT),
        'preserved_direct_bindings':2346,'metrics':metrics,
        'producer_imported':False,'distinct_implementation_same_author':True,
        'separate_researcher_review_asserted':False,
        'mutation_controls_rejected':negative,
        'conditional_bound_five_sharp_for_actual_Q':True,
        'new_ordinary_lychrel_construction_asserted':False,
        'blocking_findings':[],
        'source_sha256':{p:digest(p) for p in sources}}
    assert preserve(baseline) == 2346
    (ROOT/REPORT).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],**{k:metrics[k] for k in ('first_entry','digit_addition_columns')}}))


if __name__ == '__main__':
    main()
