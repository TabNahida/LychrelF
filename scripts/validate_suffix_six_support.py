"""Independent transposed Boolean support, scalar counts, and geometric checks.

The six-edge producer and its bitset module are not imported. Original
signed increments are processed in reverse order, with x bits inside y
rows, instead of the producer's complemented y bits inside x rows.
"""

from collections import Counter
from hashlib import sha256
import gzip
import json
from math import gcd, isqrt
from pathlib import Path

import validate_dyadic_four_suffixes as raw
from validate_dyadic_five_suffixes import check_envelope

ROOT = Path(__file__).resolve().parents[1]
NAME = 'results/suffix_six_support.json.gz'
CHECKPOINT = 'results/frontier_checkpoint_verification.json'
CHECKPOINT_SHA = '9ba53290d8cd0243bb136b26055c046fcad92251ef6ee878e71df782b5f73454'


def transpose_support(baseline, increments, band, cap):
    d0, e0 = baseline[2:]
    vectors = [(u//4, (u+v)//15) for u, v in reversed(increments)]
    low, high = -((d0-band[0])//4), (band[1]-d0)//4
    remaining_low = sum(min(0, x) for x, _ in vectors)
    remaining_high = sum(max(0, x) for x, _ in vectors)
    rows, peak = {0: (0, 1)}, 0
    for dx, dy in vectors:
        remaining_low -= min(0, dx)
        remaining_high -= max(0, dx)
        lower, upper = low-remaining_high, high-remaining_low
        following, payload = {}, 0
        for y, (origin, bits) in rows.items():
            for yy, xx in ((y, origin), (y+dy, origin+dx)):
                value = bits
                if xx < lower:
                    value >>= lower-xx
                    xx = lower
                if xx > upper:
                    continue
                if value.bit_length() > upper-xx+1:
                    value &= (1 << (upper-xx+1))-1
                if not value:
                    continue
                if yy in following:
                    previous, old = following[yy]
                    at = min(xx, previous)
                    value = (value << (xx-at)) | (old << (previous-at))
                    payload -= (old.bit_length()+7)//8
                    xx = at
                payload += (value.bit_length()+7)//8
                assert payload <= cap
                following[yy] = (xx, value)
        rows = following
        peak = max(peak, payload)
    return rows, peak


def scalar_columns(baseline, increments):
    counts = {baseline[2]: (1, baseline[3], baseline[3])}
    for u, v in reversed(increments):
        following = dict(counts)
        for d, (count, low, high) in counts.items():
            shifted = d+u
            if shifted in following:
                old_count, old_low, old_high = following[shifted]
                following[shifted] = (old_count+count, min(old_low, low+v), max(old_high, high+v))
            else:
                following[shifted] = (count, low+v, high+v)
        counts = following
    assert sum(row[0] for row in counts.values()) == 1 << len(increments)
    return counts


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    data = json.loads(gzip.decompress((ROOT/NAME).read_bytes()))
    assert data['status'] == 'complete_six_edge_affine_band_support_certified'
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    for path, expected in data['sources_sha256'].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    assert data['row_schema'] == ['d', 'minimum_e', 'support_bits_hex']
    assert data['individual_form_multiplicities_saved'] is False
    assert [row['parity'] for row in data['batches']] == ['odd', 'even']
    checks = []
    for batch in data['batches']:
        parity = batch['parity']
        cells, baseline, increments = raw.symbolic_columns(6, parity)
        assert batch['length'] == 6 and batch['baseline'] == list(baseline)
        assert batch['increments'] == [list(row) for row in increments]
        assert batch['free_bits'] == len(cells) == (42 if parity == 'odd' else 38)
        assert batch['all_word_assignments'] == 1 << len(cells)
        a, c, d0, e0 = baseline
        h, shift = 4*a*a+2*a*c+4*c*c, 2*a+8*c
        root = isqrt(h)
        assert (batch['H'], batch['linear_shift'], batch['floor_sqrt_H']) == (h, shift, root)
        raw_band = [-((root+shift)//15), (root-shift)//15]
        band = [raw_band[0]+(d0-raw_band[0]) % 4,
                raw_band[1]-(raw_band[1]-d0) % 4]
        assert batch['raw_nonpositive_band'] == raw_band and batch['band'] == band
        lattice = [(u//4, (u+v)//15) for u, v in increments]
        assert all(u % 4 == 0 and (u+v) % 15 == 0 for u, v in increments)
        index = gcd(*(u*y-v*x for u, v in increments for x, y in increments))
        assert index == batch['increment_lattice_index'] == 60
        assert batch['normalized_increment_lattice_index'] == 1
        tails = [[i, gcd(*(u*y-v*x for u, v in lattice[i:] for x, y in lattice[i:]))]
                 for i in range(0, len(lattice), 4)]
        assert tails == batch['conditional_tail_lattice_indices']
        modular = []
        for modulus in (2, 4, 8, 16, 32, 64, 128):
            residues = {(0, 0)}
            for u, v in reversed(lattice):
                residues |= {((x+u) % modulus, (y+v) % modulus) for x, y in residues}
            assert len(residues) == modulus**2
            modular.append([modulus, len(residues)])
        assert batch['full_modular_residue_controls'] == modular
        envelope = batch['positive_norm_envelope']
        positive, nonpositive = check_envelope(baseline, increments, envelope)
        assert (envelope['maximum_base'], positive, nonpositive) == (
            (106009, 81187, 1057) if parity == 'odd' else (15348, 36633, 529))
        assert batch['complete'] is True and batch['packed_payload_cap_bytes'] == 32*1024**2
        claimed = {}
        for d, e, hexadecimal in batch['rows']:
            bits = int(hexadecimal, 16)
            assert bits > 0 and bits & 1 and hex(bits) == hexadecimal
            assert d not in claimed and band[0] <= d <= band[1]
            assert (d-d0) % 4 == 0 and (d+e-d0-e0) % 15 == 0
            claimed[d] = e, bits
        assert list(claimed) == [row[0] for row in envelope['nonpositive_columns']]
        reconstructed, peak = transpose_support(baseline, increments, band, 32*1024**2)
        support_count = 0
        for y, (origin, bits) in reconstructed.items():
            while bits:
                bit = bits & -bits
                x = origin+bit.bit_length()-1
                d, e = d0+4*x, e0+15*y-4*x
                minimum_e, expected = claimed[d]
                assert e >= minimum_e and (e-minimum_e) % 15 == 0
                assert (expected >> ((e-minimum_e)//15)) & 1
                bits -= bit
                support_count += 1
        # The transposed rows contain distinct points. Containment plus equal
        # cardinality proves equality of the entire two-dimensional supports.
        assert support_count == sum(bits.bit_count() for _, bits in claimed.values())
        assert support_count == batch['support_size'] == (8752356 if parity == 'odd' else 1966651)
        scalar = scalar_columns(baseline, increments)
        extrema = [[d, low, high] for d, (_, low, high) in sorted(scalar.items())]
        assert extrema == batch['exact_column_extrema']['rows']
        assert len(extrema) == (74674 if parity == 'odd' else 33754)
        bounds = {d: b for d, b in batch['exact_extrema_norm_bounds']['bounded_columns']}
        assert len(bounds) == len(batch['exact_extrema_norm_bounds']['bounded_columns'])
        exact_positive = set()
        for d, low, high in extrema:
            j = 15*d+shift
            if j*j <= h:
                assert d not in bounds
                e_min, bits = claimed[d]
                assert (low, high) == (e_min, e_min+15*(bits.bit_length()-1))
                continue
            exact_positive.add(d)
            boundary = bounds[d]+1
            assert boundary >= 2
            k = 15*(low if j > 0 else high)-shift
            qa, qb, qc = 8*(j*j-h), 16*j*k-29*h, 8*k*k-38*h
            assert j*(j*boundary+k) > 0
            assert qa*boundary**2+qb*boundary+qc > 0
            assert 2*qa*boundary+qb > 0
        assert set(bounds) == exact_positive
        assert max(bounds.values()) == batch['exact_extrema_norm_bounds']['maximum_base'] == (
            96963 if parity == 'odd' else 14529)
        columns = [[d, count] for d, (count, _, _) in sorted(scalar.items()) if band[0] <= d <= band[1]]
        assert columns == batch['column_word_counts']
        assert sum(row[1] for row in columns) == batch['word_multiplicity']
        assert batch['word_count_field_bits'] == len(cells)+1
        checks.append({'parity': parity, 'complete_support_size': support_count,
                       'complete_d_column_word_counts': len(columns),
                       'word_multiplicity': batch['word_multiplicity'],
                       'transposed_peak_packed_bytes': peak,
                       'positive_norm_columns_checked': positive,
                       'convex_norm_base_bound': envelope['maximum_base'],
                       'complete_reachable_d_columns': len(extrema),
                       'exact_extrema_positive_columns_checked': len(bounds),
                       'exact_extrema_norm_base_bound': max(bounds.values())})
    totals = {'support_size': sum(x['complete_support_size'] for x in checks),
              'word_multiplicity': sum(x['word_multiplicity'] for x in checks),
              'all_word_assignments': 2**42+2**38}
    assert totals == data['totals']
    sources = [NAME, CHECKPOINT, 'scripts/validate_suffix_six_support.py',
               'scripts/validate_dyadic_four_suffixes.py', 'scripts/validate_dyadic_five_suffixes.py']
    report = {'status': 'complete_six_edge_support_independently_verified',
              'imports_six_edge_producer_or_support_module': False,
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'method': 'Transposed signed Boolean fibres in reverse original order, complete point containment and equal cardinality, independent scalar integer word counts, and exact supporting-halfplane envelope checks.',
              'batches': checks, 'totals': totals,
              'scope': 'Every supported form and every d-column word total is checked. Individual form multiplicities and integer-center acceptance are not claimed.',
              'sources_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}}
    (ROOT/'results/suffix_six_support_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: value for key, value in report.items() if key != 'sources_sha256'}, indent=2))


if __name__ == '__main__':
    main()
