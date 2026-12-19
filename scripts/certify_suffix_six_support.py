"""Certify compact six-edge affine bands without a decoded form table."""

from hashlib import sha256
import gzip
import json
from math import gcd, isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import certify_dyadic_four_suffixes as old
from lychrelf.suffix_bitset_support import band_support, column_extrema
from lychrelf.suffix_norm_envelopes import positive_norm_envelope

CHECKPOINT = 'results/frontier_checkpoint_verification.json'
CHECKPOINT_SHA = '9ba53290d8cd0243bb136b26055c046fcad92251ef6ee878e71df782b5f73454'


def affine(parity):
    baseline = old.center_numerator(old.word(6, parity, 0), parity)
    increments = []
    for i in range(len(old.variables(6, parity))):
        changed = old.center_numerator(old.word(6, parity, 1 << i), parity)
        assert changed[:2] == baseline[:2]
        increments.append((changed[2]-baseline[2], changed[3]-baseline[3]))
    return baseline, increments


def lattice_index(vectors):
    return gcd(*(u*y-v*x for u, v in vectors for x, y in vectors))


def exact_norm_bounds(baseline, rows):
    a, c = baseline[:2]
    h, shift = 4*a*a+2*a*c+4*c*c, 2*a+8*c
    bounds = []
    for d, low, high in rows:
        j = 15*d+shift
        if j*j <= h:
            continue
        k = 15*(low if j > 0 else high)-shift
        qa, qb, qc = 8*(j*j-h), 16*j*k-29*h, 8*k*k-38*h
        disc = qb*qb-4*qa*qc
        boundary = max(2, -k//j+1, -qb//(2*qa)+1,
                       (-qb+isqrt(max(0, disc)))//(2*qa)+1)
        assert j*(j*boundary+k) > 0
        assert qa*boundary**2+qb*boundary+qc > 0
        assert 2*qa*boundary+qb > 0
        bounds.append([d, boundary-1])
    return {'bounded_columns': bounds, 'maximum_base': max(row[1] for row in bounds)}


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    batches = []
    for parity in ('odd', 'even'):
        baseline, increments = affine(parity)
        a, c, d0, e0 = baseline
        h, shift = 4*a*a+2*a*c+4*c*c, 2*a+8*c
        root = isqrt(h)
        raw_band = [-((root+shift)//15), (root-shift)//15]
        band = [raw_band[0]+(d0-raw_band[0]) % 4,
                raw_band[1]-(raw_band[1]-d0) % 4]
        result = band_support(baseline, increments, *band)
        result['rows'] = [[d, e, hex(bits)] for d, e, bits in result['rows']]
        envelope = positive_norm_envelope(baseline, increments)
        assert [row[0] for row in result['rows']] == [row[0] for row in envelope['nonpositive_columns']]
        extrema = column_extrema(baseline, increments)
        exact_bounds = exact_norm_bounds(baseline, extrema['rows'])
        assert (len(extrema['rows']), exact_bounds['maximum_base']) == (
            (74674, 96963) if parity == 'odd' else (33754, 14529))
        lattice = [(u//4, (u+v)//15) for u, v in increments]
        congruence = []
        for modulus in (2, 4, 8, 16, 32, 64, 128):
            residues = {(0, 0)}
            for u, v in lattice:
                residues |= {((x+u) % modulus, (y+v) % modulus) for x, y in residues}
            assert len(residues) == modulus**2
            congruence.append([modulus, len(residues)])
        batch = {'length': 6, 'parity': parity, 'baseline': list(baseline),
                 'increments': [list(row) for row in increments],
                 'free_bits': len(increments), 'all_word_assignments': 1 << len(increments),
                 'H': h, 'linear_shift': shift, 'floor_sqrt_H': root,
                 'raw_nonpositive_band': raw_band, 'band': band,
                 'increment_lattice_index': lattice_index(increments),
                 'normalized_increment_lattice_index': lattice_index(lattice),
                 'conditional_tail_lattice_indices': [[i, lattice_index(lattice[i:])]
                                                      for i in range(0, len(lattice), 4)],
                 'full_modular_residue_controls': congruence,
                 'positive_norm_envelope': envelope,
                 'exact_column_extrema': extrema,
                 'exact_extrema_norm_bounds': exact_bounds, **result}
        batches.append(batch)
        print(json.dumps({'parity': parity, 'support_size': result['support_size'],
                          'word_multiplicity': result['word_multiplicity'],
                          'peak_support_bytes': max(row['packed_support_bytes'] for row in result['stages']),
                          'convex_base_bound': envelope['maximum_base'],
                          'exact_extrema_base_bound': exact_bounds['maximum_base']}), flush=True)
    sources = [CHECKPOINT, 'docs/suffix-six-support.md', 'lychrelf/suffix_bitset_support.py',
               'scripts/certify_suffix_six_support.py', 'tests/test_suffix_bitset_support.py',
               'scripts/certify_dyadic_four_suffixes.py', 'lychrelf/suffix_norm_envelopes.py']
    report = {
        'status': 'complete_six_edge_affine_band_support_certified',
        'scope': 'Complete affine support and exact per-d word totals in the nonpositive norm bands. Individual form multiplicities, integer-center classification, and Lychrel existence are not claimed.',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'row_schema': ['d', 'minimum_e', 'support_bits_hex'],
        'row_interpretation': 'Bit j denotes exactly the supported form (d, minimum_e+15*j).',
        'individual_form_multiplicities_saved': False,
        'batches': batches,
        'totals': {'support_size': sum(row['support_size'] for row in batches),
                   'word_multiplicity': sum(row['word_multiplicity'] for row in batches),
                   'all_word_assignments': sum(row['all_word_assignments'] for row in batches)},
        'sources_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
    }
    encoded = (json.dumps(report, separators=(',', ':'))+'\n').encode()
    path = ROOT/'results/suffix_six_support.json.gz'
    path.write_bytes(gzip.compress(encoded, mtime=0))
    print(json.dumps({'totals': report['totals'], 'compressed_certificate_bytes': path.stat().st_size}))


if __name__ == '__main__':
    main()
