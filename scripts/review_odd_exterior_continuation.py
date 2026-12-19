"""Root reconstruction of new startup formulas and explicit counterexamples.

Uses the older whole-integer Q engine, independently of the new head and
prefix explorer implementations. The universal proofs are reviewed in the
continuation note; these are bounded independent controls, not those proofs.
"""
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import q_step, root_cycle

REPORT = 'results/odd_exterior_continuation_review.json'


def value_of(ds, base):
    value = 0
    for d in reversed(ds):
        value = value*base+d
    return value


def ds_of(value, width, base):
    ds = []
    for _ in range(width):
        value, d = divmod(value, base)
        ds.append(d)
    assert value == 0
    return ds


def head(state, base):
    value, width = state
    return value % base + value//base**(width-1)


def startup_controls():
    checked = 0
    for m in range(9, 258, 8):
        b = 2*m+1
        for T in range(1, 2*m, 2):
            state = (2*T*(b+1)+1, 3)
            first = q_step(*state, b)
            assert first is not None and head(first,b) != b-3
            second = q_step(*first,b)
            acquires = second is not None and head(second,b) == b-3
            assert acquires == (m>=17 and T == (m-5)//4)
            if acquires:
                ds = ds_of(*second,b)
                assert ds == [b-3,b-28,b-28,b-4,0]
                assert ds[1]+ds[-2] != b+4
            checked += 1
        for W in range(1,2*m-2,2):
            delta = int(W>m)
            state = (2*W*(b+1)**2+(2-delta)*b*b+3+delta,4)
            assert (head(state,b) == b-3) == (W == 2*m-3)
            first = q_step(*state,b)
            assert first is not None
            assert (head(first,b) == b-3) == (W == 2*m-3)
            if W == 2*m-3:
                ds = ds_of(*first,b)
                pair1 = ds[1]+ds[-2]
                assert pair1 == (3*b-41 if b in (19,35) else 2*b-40)
                assert pair1 != b+4
            checked += 1
    large = []
    for m in (257,1753,8*10**8+1,8*10**35+1):
        b = 2*m+1
        T = (m-5)//4
        first = q_step(2*T*(b+1)+1,3,b)
        second = q_step(*first,b)
        assert ds_of(*second,b) == [b-3,b-28,b-28,b-4,0]
        false_T = (m-3)//2
        false_first = q_step(2*false_T*(b+1)+1,3,b)
        assert head(false_first,b) == b-4
        large.append(m)
    return {'complete_small_kernel_states':checked,'complete_m_range':'9,17,...,257',
            'large_m_startup_and_false_positive_controls':large}


def counterexample_controls():
    higher, windows = 0, 0
    for b in (3,5,19,147):
        for k in range(3,9):
            n = 2*k+2
            for sign in (-1,1):
                M = b**k+sign
                x,y = (b,b**k+b-1) if sign==-1 else (b-1,b**k+b)
                assert (y-x) % M == 0
                qx,qy = q_step(x,n,b),q_step(y,n,b)
                assert qx is not None and qy is not None
                expected = -sign*2*pow(b,n-2,M)*(b*b-1) % M
                assert (qy[0]-qx[0]) % M == expected != 0
                higher += 1
        m,D = b//2,b*b-1
        for p in range(1,9):
            a = [0]*p+[0,0,0]+[m]*p
            c = [0]*p+[b-1,b-1,0]+[m]*p
            x,y = value_of(a,b),value_of(c,b)
            n = 2*p+3
            assert (y-x) % D == 0
            assert all(a[j] == c[j] and a[-1-j] == c[-1-j] for j in range(p))
            qx,qy = q_step(x,n,b),q_step(y,n,b)
            assert qx is not None and qy is not None
            assert ds_of(*qx,b) == [0]*p+[1,0,0]+[b-1]*p+[0]
            assert ds_of(*qy,b) == [0]*(p-1)+[1,0,b-3,0,1]+[0]*(p-1)+[1]
            assert head(qx,b) != head(qy,b)
            windows += 1
    return {'higher_modulus_pairs':higher,'same_window_and_full_residue_pairs':windows}


def frozen_shell_controls():
    census = json.loads((ROOT/'results/valthree_mixed_center_census.json').read_text())
    controls = []
    for row in census['bases']:
        b, S = row['base'], row['stationary_word']
        D, h = b*b-1, 0
        for a in reversed(S):
            h = (h*b+a) % D
        assert (h+pow(b,len(S),D)-1) % D == 0
        controls.append({'base':b,'L':len(S),'h_mod_b_squared_minus_one':h})
    return controls


def temporal_counterexamples():
    b,L = 515,120
    S = [row['input_symbol'] for row in root_cycle(b)]
    assert len(S) == L
    reports = []
    for W in (225,147):
        initial = 2*W*(b+1)**2+2*b*b+3
        state = (initial,4)
        trace = []
        for time in range(241):
            ds = ds_of(*state,b)
            limit = min(L,len(ds)//2)
            match = next((j for j in range(limit) if ds[j]+ds[-1-j] != S[j]),limit)
            if time in (154,155,156,157,158,159,160,162,163,239,240):
                trace.append([time,match])
            if time < 240:
                state = q_step(*state,b)
                assert state is not None
        keyed = dict(trace)
        if W == 225:
            assert all(keyed[t] == 5 for t in range(154,160))
            assert keyed[160] == 4 and keyed[239] == keyed[240] == 0
        else:
            assert keyed[162] == 5 and keyed[163] == 4
            assert keyed[239] == keyed[240] == 2
        reports.append({'base':b,'W':W,'seed':initial,'retained_initial_width':4,
                        'all_240_maps_defined':True,'selected_prefix_events':trace})
    return reports


def main():
    startup = startup_controls()
    obstructions = counterexample_controls()
    shells = frozen_shell_controls()
    temporal = temporal_counterexamples()
    sources = (
        'scripts/review_odd_exterior_continuation.py',
        'lychrelf/auxiliary_stationary_rays.py',
        'docs/odd-kernel-head-provenance.md',
        'scripts/verify_odd_kernel_head_provenance.py',
        'results/odd_kernel_head_provenance.json',
        'docs/odd-center-return-higher-modulus-obstructions.md',
        'scripts/verify_odd_center_return_higher_modulus_obstructions.py',
        'results/odd_center_return_higher_modulus_obstructions.json',
        'docs/valthree-prefix-dynamics-exploration.md',
        'results/valthree_prefix_dynamics_exploration.json',
        'results/valthree_mixed_center_census.json',
    )
    result = {'status':'independent_startup_and_counterexample_reconstruction_passed',
        'startup':startup,'generic_quotient_obstructions':obstructions,
        'frozen_actual_stationary_shells':shells,
        'temporal_counterexamples':temporal,
        'complete_exploratory_sample_replayed':False,
        'new_universal_graph_exclusion_asserted':False,
        'source_sha256':{p:sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}}
    (ROOT/REPORT).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'small_kernel_states':startup['complete_small_kernel_states'],
        **obstructions,'reconstructed_temporal_counterexamples':len(temporal)}))


if __name__ == '__main__':
    main()
