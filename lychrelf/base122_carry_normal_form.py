"""Exact carry normalization and period-uniform exterior interface algebra."""
from collections import Counter
from .base122_recurrent_centers import cyclic_components

ROOTS = (147, 171)


def unpack(q):
    return q&1, (q>>1)&1, (q>>2)&1, (q>>3)&1, q>>4


def columns():
    result = []
    for q in range(1952):
        a, d, e, f, pending = unpack(q)
        for x in range(243):
            A, low_first = divmod(x+a, 122)
            for D in (0, 1):
                high_first = x+D-122*d
                if not 0 <= high_first < 122:
                    continue
                E, low = divmod(low_first+high_first+e, 122)
                for F in (0, 1):
                    high = low_first+high_first+F-122*f
                    if 0 <= high < 122:
                        target = A+2*D+4*E+8*F+16*high
                        result.append((q, x, target, 242-low-pending))
    return sorted(result)


def rank_witness(rows):
    """Find a full-rank GF(2) minor; two separate constants bound rank above."""
    basis, selected = {}, []
    for index, (q, x, target, y) in enumerate(rows):
        value = (1 << q) ^ (1 << target) ^ (1 << (1952+x)) ^ (1 << (1952+y))
        while value:
            pivot = (value & -value).bit_length()-1
            if pivot not in basis:
                basis[pivot] = value
                selected.append(index)
                break
            value ^= basis[pivot]
        if len(selected) == 2193:
            break
    assert len(selected) == 2193
    return selected


def monotone_equalities(rows):
    """SCC equality propagation for V(q')+W(y)<=V(q)+W(x)."""
    qclasses, wclasses = list(range(1952)), list(range(243))
    records = []
    while True:
        qedges = {(qclasses[q], qclasses[target]) for q, x, target, y in rows
                  if wclasses[x] == wclasses[y]}
        wedges = {(wclasses[x], wclasses[y]) for q, x, target, y in rows
                  if qclasses[q] == qclasses[target]}
        qc, wc = cyclic_components(qedges), cyclic_components(wedges)
        qr = {v: min(part) for part in qc for v in part}
        wr = {v: min(part) for part in wc for v in part}
        nextq = [qr.get(v, v) for v in qclasses]
        nextw = [wr.get(v, v) for v in wclasses]
        records.append({'row_classes': nextq, 'symbol_classes': nextw})
        if nextq == qclasses and nextw == wclasses:
            return records
        qclasses, wclasses = nextq, nextw


def build():
    rows = columns()
    exceptions, counts = [], Counter()
    for index, (q, x, target, y) in enumerate(rows):
        a, d, e, f, k = unpack(q)
        A, D, E, F, K = unpack(target)
        assert y == 242-(k+e-f)-(K+E-F)+123*(E-f)
        if A != d or E != f:
            exceptions.append(index)
            counts[x, A != d, E != f] += 1
            assert K in (0, 121)
        else:
            assert K-D-F == 2*x+a-244*d-122*f
            assert y+D == 242-2*x-k-a-e+244*d+122*f
    exterior = [index for index, row in enumerate(rows) if row[0] in ROOTS]
    components = cyclic_components([(rows[index][1], rows[index][3]) for index in exterior])
    assert len(components) == 1
    core = sorted(components[0])
    cyclic = [index for index in exterior if rows[index][1] in core and rows[index][3] in core]
    return {'schema': 'base122-carry-normal-form-v1', 'base': 122,
            'complete_raw_columns': rows, 'exception_column_indices': exceptions,
            'exception_counts': [[x, first, second, count]
                                 for (x, first, second), count in sorted(counts.items())],
            'exceptional_source_alphabet': [60, 121, 182],
            'normalized_pending_digit': 'r=k+e-f',
            'normalized_output_identity': 'y=242-r-r_next+123*(E-f)',
            'exterior_root_codes': list(ROOTS), 'exterior_column_indices': exterior,
            'exterior_cyclic_symbols': core, 'exterior_cyclic_column_indices': cyclic,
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
            'additive_conservation_witness_indices': rank_witness(rows),
            'additive_conservation_scope': 'V(q_next)+W(y)=V(q)+W(x) on every legal raw column',
            'nonconstant_real_additive_conservation_laws_excluded': True,
            'monotone_equality_rounds': monotone_equalities(rows),
            'monotone_potential_scope': 'V(q_next)+W(y)<=V(q)+W(x) on every legal raw column',
            'context_dependent_potentials_excluded': False,
            'naive_pending_transfer': '-2*(2*I+T)^(-1)',
            'naive_transfer_minimum_spectral_magnitude': [2, 3],
            'naive_transfer_maximum_spectral_magnitude': [2, 1],
            'naive_uniform_contraction_asserted': False}
