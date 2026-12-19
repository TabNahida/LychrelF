"""Reconstruct one absent return edge per arithmetic orbit in three bases.

Saved census records choose cheap witnesses. All chosen trajectories are then
recomputed through the earlier, frozen integer-reversal engine. The census
outcomes are not accepted as substitutes for these literal reconstructions.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import q_step, root_cycle
from lychrelf.odd_center_return_sieve import arithmetic_cycles, path_bound

RECORDS = 'results/valthree_mixed_center_census_records.txt'
REPORT = 'results/odd_center_return_sieve.json'


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def main():
    rows = [list(map(int, line.split())) for line in (ROOT/RECORDS).read_text().splitlines()]
    by_key = {(r[0], r[1], r[2]): r for r in rows}
    reports = []
    for base in (147, 2291, 3507):
        walk = root_cycle(base)
        S = [r['input_symbol'] for r in walk]
        m, L = base//2, len(S)
        assert sum(r['second_sum'] == base-1 for r in walk) == 1
        assert base % 16 == 3 and base != 224691
        assert sum(S) % (2*m) == 0
        cycles = arithmetic_cycles(base, L)
        witnesses = []
        columns = 0
        for cycle in cycles:
            # Price is only a scheduling hint; no claimed nonedge is trusted.
            chosen = min((by_key[base, 3, t] for t in cycle), key=lambda r:(r[9],r[2]))
            label = chosen[2]
            value, width = 2*label*(base+1)+1, 3
            failure = None
            for step in range(1, 2*L+1):
                nxt = q_step(value, width, base)
                columns += width if nxt is None else 2*width
                if nxt is None:
                    failure = step
                    break
                value, width = nxt
            if failure is not None:
                assert failure == chosen[3]
                witness = {'label': label, 'first_undefined_map': failure}
            else:
                low = value
                digits = []
                for _ in range(width):
                    low, digit = divmod(low, base)
                    digits.append(digit)
                assert low == 0
                match = next((j for j in range(L)
                              if digits[j]+digits[-1-j] != S[j]), L)
                assert match < L and match == chosen[5]
                witness = {'label': label, 'first_undefined_map': None,
                           'horizon': 2*L, 'first_mismatch_pair_zero_based': match,
                           'actual_pair_sum': digits[match]+digits[-1-match],
                           'required_pair_sum': S[match]}
            witness['arithmetic_cycle'] = list(cycle)
            witnesses.append(witness)
        absent = [w['label'] for w in witnesses]
        H = path_bound(base, L, absent)
        assert H is not None
        reports.append({'base': base, 'm': m, 'L': L,
            'multiplier': pow(4, 2*L, m),
            'arithmetic_cycle_length_counts': dict(sorted(Counter(map(len, cycles)).items())),
            'reconstructed_witnesses': len(witnesses),
            'undefined_witnesses': sum(w['first_undefined_map'] is not None for w in witnesses),
            'literal_addition_columns': columns,
            'acyclic': True, 'containing_graph_longest_path_bound': H,
            'empty_graph_inferred_from_selected_witnesses': False,
            'witnesses': witnesses})
        print(json.dumps({k:reports[-1][k] for k in
              ('base','reconstructed_witnesses','undefined_witnesses','literal_addition_columns')}),flush=True)
    sources = (RECORDS, 'scripts/certify_odd_center_return_sieve.py',
               'lychrelf/odd_center_return_sieve.py', 'lychrelf/auxiliary_stationary_rays.py',
               'docs/odd-center-return-arithmetic.md',
               'docs/odd-valuation-three-center-return-reduction.md',
               'docs/odd-valuation-three-five-row-research-continuation.md')
    result = {'status':'arithmetic_orbit_cuts_independently_reconstructed',
        'structural_D4_premises':'imported reviewed single-critical classification; exception excluded',
        'selection_uses_full_census':True,
        'every_selected_nonedge_recomputed':True,
        'total_reconstructed_witnesses':sum(r['reconstructed_witnesses'] for r in reports),
        'total_literal_addition_columns':sum(r['literal_addition_columns'] for r in reports),
        'bases':reports, 'new_ordinary_lychrel_construction_asserted':False,
        'source_sha256':{path:digest(path) for path in sources}}
    (ROOT/REPORT).write_text(json.dumps(result,indent=2)+'\n')


if __name__ == '__main__':
    main()
