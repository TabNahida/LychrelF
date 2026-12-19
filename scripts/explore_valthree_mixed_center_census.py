"""Complete seven-base mixed-center census, with independent integer controls.

Default: compile and enumerate all vertices. --review-only: inspect saved records,
then rerun the selected checks without reproducing all C++ digit trajectories.
The graph interpretation imports the reviewed single-critical D5 theorem; the
literal records and their no-entry assertion do not require that theorem.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import modular_orbit, root_cycle

BASES = (147, 515, 2211, 2291, 2691, 2963, 3507)
SOURCE = ROOT/'scripts/explore_valthree_mixed_center_census.cpp'
RECORDS = ROOT/'results/valthree_mixed_center_census_records.txt'
REPORT = ROOT/'results/valthree_mixed_center_census.json'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def literal_digits(value, width, base):
    out = []
    for _ in range(width):
        value, d = divmod(value, base)
        out.append(d)
    assert value == 0
    return out


def reverse(value, width, base):
    out = 0
    for _ in range(width):
        value, d = divmod(value, base)
        out = base*out+d
    assert value == 0
    return out


def hash_digits(ds):
    h = 14695981039346656037
    for d in ds:
        for x in d.to_bytes(4, 'little'):
            h = ((h ^ x)*1099511628211) % 2**64
    return h


def reconstruct(base, initial_width, t, S):
    """Independent big-integer arithmetic; no carry-column implementation imported."""
    m, L = base//2, len(S)
    delta = int(t > m)
    value = (2*t*(base+1)+1 if initial_width == 3 else
             2*t*(base+1)**2+(2-delta)*base**2+3+delta)
    width, failure, entry, match3, match4, columns = initial_width, 0, 0, -1, -1, 0
    earlier = 2*L+3-initial_width
    for step in range(1, earlier+2):
        first = value+reverse(value, width, base)
        columns += width
        if first >= base**width:
            failure = step
            break
        value = first+reverse(first, width, base)+1
        columns += width
        width += 1
        if width >= 2*L:
            ds = literal_digits(value, width, base)
            match = next((j for j in range(L) if ds[j]+ds[-j-1] != S[j]), L)
            if step == earlier:
                match3 = match
            if step == earlier+1:
                match4 = match
            if match == L:
                entry = step
                break
    ds = literal_digits(value, width, base)
    result = [base, initial_width, t, failure, entry, match3, match4,
              width, hash_digits(ds), columns]
    if entry:
        result += [width-2*L]+ds[L:-L]
    return result


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--review-only', action='store_true')
    args = p.parse_args()
    # Check exhaustiveness of the bounded arithmetic scope independently of the
    # preselected list. The root cycle is only constructed in positive bases.
    qualifying = []
    patterns = {}
    critical = {}
    for base in range(3, 3508, 16):
        if not modular_orbit(base)['positive']:
            continue
        walk = root_cycle(base)
        sites = [i for i, row in enumerate(walk) if row['second_sum'] == base-1]
        if len(sites) == 1:
            qualifying.append(base)
            patterns[base] = [row['input_symbol'] for row in walk]
            critical[base] = sites[0]
    assert tuple(qualifying) == BASES
    inputs = ''.join(f'{b} {len(patterns[b])} '+ ' '.join(map(str,patterns[b]))+'\n'
                     for b in BASES)
    if not args.review_only:
        with tempfile.TemporaryDirectory(prefix='valthree-mixed-census-') as tmp:
            binary = str(Path(tmp)/'enumerate')
            subprocess.run(['g++','-O3','-std=c++17',str(SOURCE),'-o',binary],check=True)
            with RECORDS.open('w') as out:
                subprocess.run([binary], input=inputs, text=True, stdout=out, check=True)
    rows = [list(map(int,r.split())) for r in RECORDS.read_text().splitlines()]
    by_key = {(r[0],r[1],r[2]):r for r in rows}
    expected_keys = {(b,w,t) for b in BASES for w in (3,4)
                     for t in range(1,b-(1 if w == 3 else 3),2)}
    assert len(rows) == len(by_key) and set(by_key) == expected_keys
    assert all(len(r) == 10 and r[4] == 0 for r in rows), 'an S entry requires separate analysis'
    assert all(r[3] == 0 or (r[5] < 0 and r[6] < 0) or r[6] < 0 for r in rows)
    summaries, checks = [], []
    for b in BASES:
        rs = [r for r in rows if r[0] == b]
        L, m = len(patterns[b]), b//2
        width_summaries = []
        for w in (3,4):
            wr = [r for r in rs if r[1] == w]
            width_summaries.append(dict(width=w,vertices=len(wr),
                first_sum_failures=sum(bool(r[3]) for r in wr),
                survives_both_horizons=sum(not r[3] for r in wr),
                earlier_prefix_counts=dict(sorted(Counter(r[5] for r in wr if r[5]>=0).items())),
                later_prefix_counts=dict(sorted(Counter(r[6] for r in wr if r[6]>=0).items())),
                failure_time_counts=dict(sorted(Counter(r[3] for r in wr if r[3]).items()))))
            # Boundary points and the strongest observed S-prefix and longest-
            # surviving failure all receive a literal integer reconstruction.
            selected = {1, max(r[2] for r in wr), m}
            selected.add(max(wr,key=lambda r:(max(r[5:7]),r[2]))[2])
            failures = [r for r in wr if r[3]]
            if failures:
                selected.add(max(failures,key=lambda r:r[3])[2])
            for t in sorted(selected):
                expected = by_key[(b,w,t)]
                actual = reconstruct(b,w,t,patterns[b])
                assert actual == expected, (b,w,t,actual,expected)
                checks.append(dict(base=b,width=w,parameter=t,record=actual))
        summaries.append(dict(base=b,m=m,pair_count=L,critical_phase=critical[b],
            stationary_word=patterns[b],vertices=len(rs),edges=[],
            first_sum_failures=sum(bool(r[3]) for r in rs),
            survives_both_horizons=sum(not r[3] for r in rs),
            max_stationary_prefix_at_horizons=max(max(r[5:7]) for r in rs),
            addition_columns=sum(r[9] for r in rs),widths=width_summaries))
    report = dict(schema='valthree-mixed-center-census-v1',
        scope='all stationary-positive single-critical b<=3507 with v2(b+5)=3',
        graph_interpretation='conditional on the reviewed single-critical D5 and center theorems',
        result='empty mixed return graph in all seven bases',
        universal_graph_emptiness_asserted=False,
        arbitrary_auxiliary_termination_asserted=False,
        ordinary_lychrel_construction_asserted=False,
        bases=summaries,total_vertices=len(rows),total_edges=0,
        total_addition_columns=sum(r[9] for r in rows),
        integer_reconstruction_count=len(checks),integer_reconstructions=checks,
        input_sha256=hashlib.sha256(inputs.encode()).hexdigest(),
        record_fields=['base','initial_width','parameter','first_undefined_map_or_zero',
            'first_S_map_or_zero','earlier_horizon_matching_pairs_or_minus_one',
            'later_horizon_matching_pairs_or_minus_one','last_defined_width',
            'last_defined_digits_fnv1a64_le32','addition_columns'],
        sources={str(x.relative_to(ROOT)):sha(x) for x in (SOURCE,Path(__file__),RECORDS)})
    REPORT.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ('total_vertices','total_edges','total_addition_columns',
                                           'integer_reconstruction_count')}))


if __name__ == '__main__':
    main()
