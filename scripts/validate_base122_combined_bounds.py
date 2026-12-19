"""Combine verified finite escape and census bounds without widening their scope."""
from hashlib import sha256
import gzip
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CHECKPOINT = 'results/boundary_checkpoint_verification.json'
CHECKPOINT_SHA = '3015e952fde13693880779869aa6381cdb5f0268879d6986c647f6eff1a4a2bf'
PACKAGES = ('base122_recurrent_centers', 'base122_center_search')
LOCAL = ('docs/base122-combined-bounds.md', 'scripts/validate_base122_combined_bounds.py',
         'tests/test_base122_combined_bounds.py')


def read(name):
    data = (ROOT/name).read_bytes()
    return json.loads(gzip.decompress(data) if name.endswith('.gz') else data)


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def derive(recurrent, search):
    assert recurrent['maximum_dead_prefix_rank'] == 27
    assert recurrent['departure_rank'] == 26
    assert recurrent['finite_forcing_successful_maps'] == 29
    assert recurrent['same_padded_seed_infinite_survival_equivalence'] is True
    assert recurrent['infinite_narrow_one_step_padding_necessity'] is True
    assert recurrent['padding'] == [199, 109, 129, 116]
    assert search['solver_unsat_used_as_proof'] is False
    assert search['infinite_seed_found'] is False
    rows = search['census']
    assert [row['width'] for row in rows] == list(range(10))
    assert sum(row['sources'] for row in rows) == 86097312
    expected_counts = (1, 1, 243, 241, 59049, 58569, 14348907, 14232249)
    expected_maxima = (4, 3, 130, 129, 166, 165, 262, 286)
    table = []
    for width in range(8):
        row = rows[width]
        # In this census schema modulus=1 removes only the modulo-121 filter;
        # the modulo-123 condition remains mandatory at every odd width.
        assert row['modulus'] == 1
        assert row['sources'] == expected_counts[width]
        assert row['maximum_successes'] == expected_maxima[width]
        assert row['survivors'] == 0 and row['cap'] > row['maximum_successes']
        assert sum(row['failure_times']) == row['sources']
        assert max(i for i, count in enumerate(row['failure_times']) if count) == row['maximum_successes']
        if width:
            table.append({'narrow_width': width+7, 'residual_width': width,
                          'residual_mod123': 112 if width % 2 else None,
                          'census_sources': row['sources'], 'broad_bound': row['maximum_successes'],
                          'narrow_bound': max(28, row['maximum_successes']+28)})
    bounds = [table[0]['narrow_bound']+8-n for n in range(8)]
    bounds += [row['narrow_bound'] for row in table]
    assert bounds == [39, 38, 37, 36, 35, 34, 33, 32, 31, 158, 157, 194, 193, 290, 314]
    return table, bounds


def number(digits):
    return sum(d*122**i for i, d in enumerate(digits))


def literal_controls():
    image_sources = valid_images = twisted_sources = 0
    for width in (0, 2, 4):
        for sums in product(range(243), repeat=width//2):
            digits = [min(s, 121) for s in sums]+[max(s-121, 0) for s in reversed(sums)]
            value = number(digits)
            power = 122**width
            h = value+number(digits[::-1])+1-power
            image_sources += 1
            if not 0 <= h < power:
                continue
            work, rev = h, 0
            for _ in range(width):
                work, digit = divmod(work, 122)
                rev = rev*122+digit
            out = 113*power-1-h-rev
            assert out % 123 == 112
            valid_images += 1
    padding = (199, 109, 129, 116)
    for width in (1, 3):
        for sums in product(range(243), repeat=width//2):
            for middle in range(122):
                digits = [min(s, 121) for s in sums]+[middle]+[max(s-121, 0) for s in reversed(sums)]
                outside = [min(s, 121) for s in padding]+[121-d for d in digits]
                outside += [max(s-121, 0) for s in reversed(padding)]
                assert number(outside) % 123 == (101-number(digits)) % 123
                twisted_sources += 1
    assert image_sources == 59293 and twisted_sources == 29768
    return {'even_width_radial_sources': image_sources, 'defined_images': valid_images,
            'odd_width_radial_padding_sources': twisted_sources}


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    inputs = [CHECKPOINT, *LOCAL]
    data = {}
    for package in PACKAGES:
        certificate = 'results/'+package+'_certificate.json.gz'
        validation = 'results/'+package+'_validation.json'
        inputs.extend((certificate, validation))
        cert, check = read(certificate), read(validation)
        assert check['certificate'] == certificate
        assert check['certificate_sha256'] == digest(certificate)
        expected_status = (package+'_verified' if package.endswith('search') else
                           package+'_independently_verified')
        assert check['status'] == expected_status
        for obj in (cert, check):
            assert obj['checkpoint'] == CHECKPOINT and obj['checkpoint_sha256'] == CHECKPOINT_SHA
            assert obj['preserved_non_overview_bindings'] == 3122
        for name, expected in cert['source_hashes'].items():
            assert digest(name) == expected, name
        data[package] = cert
        if package.endswith('search'):
            assert check['complete_second_column_replay'] is True
            assert check['independent_generating_function_counts'] is True
            assert check['census_sources'] == 86097312
    table, bounds = derive(*(data[package] for package in PACKAGES))
    report = {'status': 'base122_combined_bounds_verified',
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'source_hashes': {name: digest(name) for name in sorted(inputs)},
              'literal_residue_controls': literal_controls(), 'width_bounds': table,
              'narrow_width_lifetime_bounds': bounds,
              'all_narrow_widths_through_fourteen_terminate': True,
              'maximum_bound': max(bounds), 'whole_census_reconstructed_by_this_script': False,
              'unfiltered_odd_broad_termination_asserted': False,
              'all_width_termination_asserted': False, 'ordinary_lychrel_existence_asserted': False}
    (ROOT/'results/base122_combined_bounds_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
