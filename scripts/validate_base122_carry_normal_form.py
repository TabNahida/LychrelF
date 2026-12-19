"""Independent Boolean raw columns, normalized identities and exact rank witness."""
from collections import Counter
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/periodic_checkpoint_verification.json'
CHECKPOINT_SHA = 'd0b5b6106baafa716a9a7840fa93463c2beb4ae2879e1a311f6d18bdb4b8a68f'
CERTIFICATE = 'results/base122_carry_normal_form_certificate.json.gz'
REPORT = 'results/base122_carry_normal_form_validation.json'
BOUND_FILES = {
    CHECKPOINT, 'lychrelf/base122_carry_normal_form.py',
    'scripts/certify_base122_carry_normal_form.py',
    'scripts/validate_base122_carry_normal_form.py',
    'tests/test_base122_carry_normal_form.py',
    'docs/base122-carry-normal-form.md',
    'lychrelf/base122_recurrent_centers.py',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
    'docs/base122-periodic-interfaces.md',
    'docs/base122-recurrent-centers.md',
    'docs/base122-ancestral-region.md',
    'results/base122_periodic_interfaces_certificate.json.gz',
    'results/base122_periodic_interfaces_validation.json',
    'results/base122_ancestral_region_certificate.json.gz',
    'results/base122_ancestral_region_validation.json',
}
EXCEPTIONS = [[60, False, True, 488], [121, True, False, 488],
              [121, True, True, 488], [182, False, True, 488]]


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def bits(q):
    pending, encoded = divmod(q, 16)
    return tuple((encoded // 2**i) % 2 for i in range(4))+(pending,)


@lru_cache(None)
def raw_columns():
    """Explicit sixteen-bit choices; no producer arithmetic or saved graph used."""
    rows = []
    for pending in range(122):
        for outer in range(16):
            a, d, e, f = ((outer >> i) & 1 for i in range(4))
            q = 16*pending+outer
            for inner in range(16):
                A, D, E, F = ((inner >> i) & 1 for i in range(4))
                for x in range(243):
                    u, v = x+a-122*A, x+D-122*d
                    if not 0 <= u < 122 or not 0 <= v < 122:
                        continue
                    low, high = u+v+e-122*E, u+v+F-122*f
                    if 0 <= low < 122 and 0 <= high < 122:
                        rows.append((q, x, inner+16*high, 242-low-pending))
    assert len(rows) == 474336
    return tuple(sorted(rows))


def verify_columns(data):
    rows = raw_columns()
    assert tuple(map(tuple, data['complete_raw_columns'])) == rows
    exceptional, counts = [], Counter()
    for index, (q, x, target, y) in enumerate(rows):
        a, d, e, f, k = bits(q)
        A, D, E, F, K = bits(target)
        r, following = k+e-f, K+E-F
        assert -1 <= r <= 122 and -1 <= following <= 122
        assert y+r+following-242 == 123*(E-f)
        assert K == 2*x+a+D-122*(A+d)+F-122*f
        assert y+2*x == 242-k-a-e+122*d+122*A+122*E-D
        if A != d or E != f:
            assert x in (60, 121, 182) and K in (0, 121)
            exceptional.append(index)
            counts[x, A != d, E != f] += 1
        else:
            assert K-D-F == 2*x+a-244*d-122*f
            assert y+D == 242-2*x-k-a-e+244*d+122*f
    assert data['exception_column_indices'] == exceptional and len(exceptional) == 1952
    actual = [[x, first, second, count] for (x, first, second), count in sorted(counts.items())]
    assert data['exception_counts'] == actual == EXCEPTIONS
    return rows


def components(vertices, edges):
    """Independent bitset transitive closure; return all SCCs, including singletons."""
    vertices = sorted(vertices)
    index = {v: i for i, v in enumerate(vertices)}
    reach = [1 << i for i in range(len(vertices))]
    for a, b in edges:
        reach[index[a]] |= 1 << index[b]
    for k in range(len(vertices)):
        bit, targets = 1 << k, reach[k]
        for i in range(len(vertices)):
            if reach[i] & bit:
                reach[i] |= targets
    remaining = set(range(len(vertices)))
    result = []
    while remaining:
        i = min(remaining)
        part = {j for j in remaining if reach[i] & (1 << j) and reach[j] & (1 << i)}
        result.append(tuple(vertices[j] for j in sorted(part)))
        remaining -= part
    return result


def verify_exterior(data, rows):
    exterior = [i for i, row in enumerate(rows) if row[0] in (147, 171)]
    assert data['exterior_column_indices'] == exterior and len(exterior) == 486
    edges = {(rows[i][1], rows[i][3]) for i in exterior}
    groups = components(range(243), edges)
    cyclic = [part for part in groups if len(part) > 1 or (part[0], part[0]) in edges]
    assert len(cyclic) == 1 and len(cyclic[0]) == 105
    core = set(cyclic[0])
    selected = [i for i in exterior if rows[i][1] in core and rows[i][3] in core]
    assert data['exterior_cyclic_symbols'] == sorted(core)
    assert data['exterior_cyclic_column_indices'] == selected and len(selected) == 400
    eligible = [i for i in exterior if rows[i][3] >= 121]
    assert len(eligible) == 450
    for i in eligible:
        q, x, target, y = rows[i]
        a, d, e, f, k = bits(q)
        A, D, E, F, K = bits(target)
        z, following = x-121, y-121
        assert A == 1 and E == f
        assert following == 113-2*z+121*f-D
        assert K == 2*z-1+D+F-122*f
        assert K+E-F == 112-following
    return len(core), len(selected), len(eligible)


def verify_rank_witness(indices, rows):
    assert indices == sorted(set(indices)) and len(indices) == 2193
    assert all(type(i) is int and 0 <= i < len(rows) for i in indices)
    basis = {}
    for index in reversed(indices):
        q, x, target, y = rows[index]
        row = (1 << q) ^ (1 << target) ^ (1 << (1952+x)) ^ (1 << (1952+y))
        while row:
            pivot = row.bit_length()-1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
        assert row, 'dependent conservation-law witness row'
    assert len(basis) == 2193
    # The two disjoint constant vectors solve every equation. Together with
    # the odd full-rank minor, this bounds the real and GF(2) nullities by two.
    return len(basis)


def verify_monotone_rounds(saved, rows):
    qclasses, wclasses = list(range(1952)), list(range(243))
    summaries = []
    assert len(saved) == 5
    for record in saved:
        qedges = {(qclasses[q], qclasses[target]) for q, x, target, y in rows
                  if wclasses[x] == wclasses[y]}
        wedges = {(wclasses[x], wclasses[y]) for q, x, target, y in rows
                  if qclasses[q] == qclasses[target]}
        qc = components(set(qclasses), qedges)
        wc = components(set(wclasses), wedges)
        qrep = {v: min(part) for part in qc for v in part}
        wrep = {v: min(part) for part in wc for v in part}
        nextq, nextw = [qrep[v] for v in qclasses], [wrep[v] for v in wclasses]
        assert record == {'row_classes': nextq, 'symbol_classes': nextw}
        summaries.append([len(set(nextq)), len(set(nextw))])
        qclasses, wclasses = nextq, nextw
    assert summaries == [[1924,124], [565,112], [477,2], [21,2], [21,2]]
    largest = Counter(qclasses).most_common(1)[0]
    assert largest[1] == 1932 and qclasses[147] == qclasses[171] == qclasses[10] == largest[0]
    assert len(set(wclasses[1:242])) == 1 and wclasses[0] == wclasses[242] != wclasses[1]
    return summaries


def check_scope(data):
    expected = {
        'schema': 'base122-carry-normal-form-v1', 'base': 122,
        'exceptional_source_alphabet': [60,121,182],
        'normalized_pending_digit': 'r=k+e-f',
        'normalized_output_identity': 'y=242-r-r_next+123*(E-f)',
        'exterior_root_codes': [147,171],
        'exterior_recurrence': 'z_next=113-2*z+121*f-D',
        'exterior_next_normalized_pending': 'r_next=112-z_next',
        'exterior_cycle_applies_to_every_positive_temporal_period': True,
        'exterior_cycle_requires_all_phases_in_broad_domain': True,
        'finite_center_acceptance_inferred': False,
        'arbitrary_period_spatial_extension_asserted': False,
        'all_period_periodic_limits_excluded': False,
        'all_width_termination_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'additive_conservation_variable_count': 2195,
        'additive_conservation_rank': 2193,
        'additive_conservation_scope': 'V(q_next)+W(y)=V(q)+W(x) on every legal raw column',
        'nonconstant_real_additive_conservation_laws_excluded': True,
        'monotone_potential_scope': 'V(q_next)+W(y)<=V(q)+W(x) on every legal raw column',
        'context_dependent_potentials_excluded': False,
        'naive_pending_transfer': '-2*(2*I+T)^(-1)',
        'naive_transfer_minimum_spectral_magnitude': [2,3],
        'naive_transfer_maximum_spectral_magnitude': [2,1],
        'naive_uniform_contraction_asserted': False,
    }
    for key, value in expected.items():
        assert type(data[key]) is type(value) and data[key] == value, key
    other = {'complete_raw_columns', 'exception_column_indices', 'exception_counts',
             'exterior_column_indices', 'exterior_cyclic_symbols',
             'exterior_cyclic_column_indices', 'additive_conservation_witness_indices',
             'monotone_equality_rounds', 'checkpoint', 'checkpoint_sha256',
             'preserved_non_overview_bindings', 'source_hashes'}
    assert set(data) == set(expected) | other
    return expected


def check_bindings(data):
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == 3544
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3544
    assert set(data['source_hashes']) == BOUND_FILES
    for path, expected in data['source_hashes'].items():
        assert digest(path) == expected, path


def validate(data, bindings=True):
    scope = check_scope(data)
    if bindings:
        check_bindings(data)
    rows = verify_columns(data)
    symbols, arcs, eligible = verify_exterior(data, rows)
    rank = verify_rank_witness(data['additive_conservation_witness_indices'], rows)
    summaries = verify_monotone_rounds(data['monotone_equality_rounds'], rows)
    return {'status': 'base122_carry_normal_form_independently_verified',
            'certificate': CERTIFICATE, 'certificate_sha256': digest(CERTIFICATE),
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3544,
            'raw_carry_states': 1952, 'complete_raw_columns': len(rows),
            'exceptional_columns': 1952, 'exceptional_source_alphabet': [60,121,182],
            'exception_counts': EXCEPTIONS,
            'exterior_raw_columns': 486, 'exterior_domain_compatible_columns': eligible,
            'exterior_cyclic_symbols': symbols, 'exterior_cyclic_labelled_arcs': arcs,
            'exterior_cycle_applies_to_every_positive_temporal_period': True,
            'additive_conservation_variable_count': 2195, 'additive_conservation_rank': rank,
            'additive_conservation_real_nullity': 2,
            'monotone_equality_class_counts': summaries,
            'monotone_common_row_class_size': 1932,
            'imports_new_producer_arithmetic': False,
            'arbitrary_period_spatial_extension_asserted': False,
            'all_period_periodic_limits_excluded': False,
            'all_width_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False} | scope


def main():
    data = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    report = validate(data)
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
