"""Separate researcher review of the complete short fourth-entry obstruction."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import copy
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_five_row_checkpoint_verification.json'
BASELINE_SHA = 'cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439'
NOTE = 'docs/odd-valuation-three-exceptional-fourth-entry-review.md'
SCRIPT = 'scripts/review_odd_valuation_three_exceptional_fourth_entry.py'
REPORT = 'results/odd_valuation_three_exceptional_fourth_entry_review.json'
CERT = 'results/odd_valuation_three_exceptional_fourth_entry_certificate.json.gz'
B, M = 224691, 112345


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def read(name):
    raw = (ROOT/name).read_bytes()
    return json.loads(gzip.decompress(raw) if name.endswith('.gz') else raw)


def columns(row, wanted):
    a, d, e, f, p = row
    result = []
    for A, D, E, F in product((0, 1), repeat=4):
        numerator = wanted-p-a-D-e+B*(A+d+E)
        if numerator % 2:
            continue
        x = numerator//2
        u, v = x+a-B*A, x+D-B*d
        low, pending = u+v+e-B*E, u+v+F-B*f
        if 0 <= x <= 2*B-2 and all(0 <= z < B for z in (p,u,v,low,pending)):
            assert low+p == wanted
            result.append((x, (A,D,E,F,pending)))
    return result


def add(digits, carry):
    out = []
    for x, y in zip(digits, reversed(digits)):
        total = x+y+carry
        carry = int(total >= B)
        out.append(total-B*carry)
    return out, carry


def reference():
    states, outputs = [(0,0,14042)], []
    for index in range(24):
        a, d, p = states[-1]
        choices = []
        for D in (0,1):
            q = B*(1+d)-2*p-1+a-2*D
            if (0 <= q <= M if D == 0 else M <= q <= 2*M):
                x = B*(1+d)-p-1-D
                target = (d,D,1-d,1-D,q)
                if (x,target) in columns((a,d,1-a,1-d,p),x):
                    choices.append(((d,D,q),x))
        assert len(choices) == 1
        state, x = choices[0]
        states.append(state)
        outputs.append(x-M*int(index in (2,3)))
    assert states[-1] == (0,0,1) and states[3] == (0,0,M)
    assert (0,0,1) not in states[:-1]
    assert (1,1,2*M-1) not in states
    return states, outputs


def obstruction(final):
    assert len(final) == 320
    closed = [s for s in final if s[1][0] == s[1][1] and s[1][2] == s[1][3]]
    assert len(closed) == 96
    assert {s[:2] for s in closed} == {
        ((1,0,1,f,f),(0,0,h,h,168506)) for f,h in product((0,1),repeat=2)}
    for inner, middle, _ in closed:
        digits, carry = add([middle[4]], inner[0])
        assert (digits,carry,inner[1]) == ([112322],1,0)
    return len(closed)


def main():
    assert digest(BASELINE) == BASELINE_SHA and preserve(read(BASELINE)) == 2346
    saved = read(CERT)
    for source, checksum in saved['source_sha256'].items():
        assert digest(source) == checksum
    validation = read('results/odd_valuation_three_exceptional_fourth_entry_validation.json')
    for source, checksum in validation['source_sha256'].items():
        assert digest(source) == checksum
    refs, outputs = reference()
    p = saved['product']
    assert json.loads(json.dumps(refs)) == p['references'] and outputs == p['outputs']
    frontier = {tuple((0,0,1 if row < 2 else e,flags[row],
                       14042-(1 if row < 2 else e)+flags[row]) for row in range(3))
                for e in (0,1) for flags in product((0,1),repeat=3)}
    layers = [frontier]
    last = set()
    for index, output in enumerate(outputs):
        nxt = set()
        for stack in frontier:
            partial = [((),(),output)]
            for row in stack:
                partial = [(path+(target,),inputs+(x,),x)
                           for path,inputs,y in partial for x,target in columns(row,y)]
            for target, inputs, _ in partial:
                nxt.add(target)
                if index == 23:
                    last.add((stack,target,inputs))
        frontier = nxt
        layers.append(frontier)
    for rebuilt, expected in zip(layers,p['layers']):
        assert json.loads(json.dumps(sorted(rebuilt))) == expected
    assert len(layers) == len(p['layers']) == 25
    expected_edges = {(tuple(map(tuple,e['source'])),tuple(map(tuple,e['target'])),tuple(e['inputs']))
                      for e in p['last_edges']}
    assert last == expected_edges and len(last) == 928
    assert sum(map(len,layers)) == 2688
    assert obstruction(frontier) == 96
    rejected = []
    changed = set(frontier)
    changed.pop()
    variants = [('omitted_terminal_stack',changed)]
    for label,position,value in [('changed_center',1,168505),('wrong_required_carry',0,1)]:
        altered = copy.deepcopy(sorted(frontier))
        for index, stack in enumerate(altered):
            if stack[1][0] == stack[1][1] and stack[1][2] == stack[1][3]:
                rows = [list(row) for row in stack]
                rows[position][4 if position == 1 else 1] = value
                altered[index] = tuple(map(tuple,rows))
                break
        variants.append((label,altered))
    for label, altered in variants:
        try:
            obstruction(altered)
        except AssertionError:
            rejected.append(label)
        else:
            raise AssertionError(label)
    sources = (BASELINE,NOTE,SCRIPT,CERT,
        'docs/odd-valuation-three-exceptional-fourth-entry.md',
        'scripts/certify_odd_valuation_three_exceptional_fourth_entry.py',
        'scripts/validate_odd_valuation_three_exceptional_fourth_entry.py',
        'results/odd_valuation_three_exceptional_fourth_entry_validation.json',
        'docs/odd-valuation-three-local-windows.md',
        'docs/odd-valuation-three-fourth-entry-center-filter.md',
        'docs/odd-valuation-three-fourth-entry-center-filter-review.md',
        'docs/odd-higher-valuation-short-entry-review.md',
        'scripts/validate_binary_guarded_returns.py')
    report = dict(status='exceptional_fourth_entry_separate_researcher_review_passed',
        baseline=BASELINE,baseline_sha256=BASELINE_SHA,
        preserved_direct_bindings=2346,complete_layers_compared=25,
        complete_stack_records_compared=2688,complete_final_edges_compared=928,
        middle_closed_terminals=96,forced_center=168506,
        actual_first_outgoing_carry=1,required_first_outgoing_carry=0,
        strict_digit_excess=112323,global_D4_assumed=False,
        separate_researcher_from_package_author=True,
        producer_or_validator_imported=False,blocking_findings=[],
        mutation_controls_rejected=rejected,
        ordinary_lychrel_construction_asserted=False,
        source_sha256={name:digest(name) for name in sources})
    assert preserve(read(BASELINE)) == 2346
    (ROOT/REPORT).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k != 'source_sha256'}))


if __name__ == '__main__':
    main()
