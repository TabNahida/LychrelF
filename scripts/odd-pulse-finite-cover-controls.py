"""Validate the archived finite sufficient-window cover without rerunning it."""
from array import array
from collections import Counter
from hashlib import sha256
from pathlib import Path
import gzip
import json
import sys

from validate_binary_guarded_returns import preserve

ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/residual_pulse_checkpoint_verification.json'
BASELINE_SHA = 'b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84'
SCAN = 'results/odd-pulse-finite-cover-scan.json'
BENCHMARK = 'results/odd-pulse-finite-cover-benchmark.json'
PHASES = 'results/odd-pulse-finite-cover-phases.u16.gz'
REPORT = 'results/odd-pulse-finite-cover-controls.json'
EXPECTED_FAILURES = [28197, 41605, 125829, 153957, 163845, 267813, 449829,
                     617093, 652805, 791845, 2621445, 3406053, 10496005,
                     41893605, 41943045, 115050789, 167731205]


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def first_hit(n, cap=3998):
    """Selected controls use radial ceil/floor endpoints, not scaled w bounds."""
    m = (n-9)//4
    w, last = n-3, 0
    for t in range(2, cap+1, 2):
        s = 2*t-3+4*((t-2)//3)
        if m < 9*s+24:
            return {'N': n, 'last_tested_phase': last, 'first_untested_phase': t,
                    'memory_at_first_untested_phase': s,
                    'reason': 'local_size_guard_exhausted'}
        last = t
        lower = (7*m+s-6+15)//16
        upper = (23*m-s-12)//32
        for label, value, shift in (('C', w, 2), ('A', w, 2*m+6),
                                    ('-C', (-w) % n, 2), ('-A', (-w) % n, 2*m+6)):
            if lower <= value-shift <= upper:
                return {'N': n, 'phase': t, 'memory': s, 'coordinate': w,
                        'region': label, 'extinction_by': t+4}
        w = 4*w % n
    t = cap+2
    return {'N': n, 'last_tested_phase': last, 'first_untested_phase': t,
            'memory_at_first_untested_phase': 2*t-3+4*((t-2)//3),
            'reason': 'phase_horizon_exhausted'}


def check_archive(scan):
    compressed = (ROOT/PHASES).read_bytes()
    raw = gzip.decompress(compressed)
    assert len(raw) == 33551428
    assert sha256(raw).hexdigest() == '4481c6b5a8f0f72bac2b12b5b6db970aaa61831ed7feb675eb21e1b304a2c3eb'
    phases = array('H')
    assert phases.itemsize == 2
    phases.frombytes(raw)
    if sys.byteorder != 'little':
        phases.byteswap()
    count = (scan['upper_exclusive']-1-scan['lower_inclusive'])//16+1
    assert count == len(phases) == scan['moduli_tested'] == 16775714
    counts = Counter(phases)
    assert all(t == 0 or (2 <= t <= 3998 and t % 2 == 0) for t in counts)
    assert counts.pop(0) == scan['cover_failures'] == 17
    assert dict(sorted(counts.items())) == {int(k): v for k,v in scan['first_hit_phase_histogram'].items()}
    assert sum(counts.values()) == scan['covered_moduli'] == 16775697
    assert max(counts) == scan['maximum_first_hit_phase'] == 120
    assert counts[120] == 3
    assert sum(t*n for t,n in counts.items()) == 492473576
    zero_moduli = [24037+16*i for i,t in enumerate(phases) if t == 0]
    assert zero_moduli == EXPECTED_FAILURES == [row['N'] for row in scan['failures']]
    checked_points = sum(t*n//2 for t,n in counts.items())
    checked_points += sum(row['last_tested_phase']//2 for row in scan['failures'])
    assert checked_points == scan['tested_even_phase_points'] == 246261907
    maximum_moduli = [24037+16*i for i,t in enumerate(phases) if t == 120]
    return phases, {
        'encoding': 'uint16 little-endian first even hit, zero on failure; ascending N with step16',
        'phase_words_checked': len(phases), 'uncompressed_bytes': len(raw),
        'uncompressed_sha256': sha256(raw).hexdigest(),
        'compressed_bytes': len(compressed), 'compressed_sha256': sha256(compressed).hexdigest(),
        'successful_first_phase_sum': 492473576,
        'first_hit_histogram_bins': len(counts),
        'maximum_first_hit_moduli': maximum_moduli,
        'mathematical_endpoint_test_replayed_for_every_archived_success': False,
    }


def check_benchmark(phases):
    benchmark = json.loads((ROOT/BENCHMARK).read_text())
    assert benchmark['lower_inclusive'] == 24037
    assert benchmark['upper_exclusive'] == 2**20
    count = (2**20-1-24037)//16+1
    assert count == benchmark['moduli_tested'] == 64034
    values = Counter(phases[:count])
    assert values.pop(0) == benchmark['cover_failures'] == 10
    assert dict(sorted(values.items())) == {int(k): v for k,v in benchmark['first_hit_phase_histogram'].items()}
    assert sum(values.values()) == benchmark['covered_moduli'] == 64024
    assert max(values) == benchmark['maximum_first_hit_phase'] == 84
    assert sum(t*n//2 for t,n in values.items())+sum(r['last_tested_phase']//2 for r in benchmark['failures']) == 700096
    assert [r['N'] for r in benchmark['failures']] == EXPECTED_FAILURES[:10]
    return {'moduli': count, 'failures': 10, 'tested_even_phase_points': 700096,
            'maximum_first_hit_phase': 84, 'benchmark_matches_full_trace_prefix': True}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2216
    scan = json.loads((ROOT/SCAN).read_text())
    assert scan['status'] == 'finite_sufficient_window_scan_completed'
    assert scan['lower_inclusive'] == 24037 and scan['upper_exclusive'] == 2**28
    assert scan['modulus_stride'] == 16 and scan['modulus_residue'] == 5
    assert scan['even_phase_lower'] == 2 and scan['even_phase_upper'] == 3998
    assert scan['maximum_certified_extinction_phase'] == 124
    assert sum(scan['interval_counts'].values()) == scan['covered_moduli']
    assert scan['size_guard_failures'] == 7 and scan['phase_horizon_failures'] == 10
    assert Counter(r['last_tested_phase'] for r in scan['failures']) == {int(k): v for k,v in scan['failure_last_tested_phase_histogram'].items()}
    for row in scan['failures']:
        assert first_hit(row['N']) == row
    for row in scan['successive_delay_records']:
        assert first_hit(row['N']) == row
    phases, archive = check_archive(scan)
    maximum_controls = [first_hit(n) for n in archive['maximum_first_hit_moduli']]
    assert all(row['phase'] == 120 for row in maximum_controls)
    benchmark = check_benchmark(phases)
    assert 2*3998-3+4*((3998-2)//3) == 13321
    assert 8012//2-8 == 3998
    assert 3*8012 == 24036
    assert 87*2**28+8*13321+82 < 2**35
    sources = (
        'docs/odd-pulse-finite-cover-scan.md',
        'scripts/odd-pulse-finite-cover-scan.cpp',
        'scripts/odd-pulse-finite-cover-controls.py',
        SCAN, BENCHMARK, PHASES,
        'docs/odd-pulse-short-memory-fatal-words.md',
        'docs/odd-pulse-short-memory-fatal-words-review.md',
        'docs/odd-pulse-critical-root-cocycle.md',
        'docs/odd-pulse-lifted-memory.md',
        'docs/odd-pulse-character-bound.md',
        'docs/odd-pulse-residual-arithmetic.md',
        'docs/odd-pulse-residual-research-continuation.md',
    )
    report = {
        'status': 'finite_sufficient_window_archive_and_selected_controls_verified',
        'theorem': 'Every N=5 mod16 in [24037,2^28), except the recorded17, has an exact four-column hit by120; for a qualifying reference with L>8004 this yields extinction by124.',
        'root_parities_for_local_cover': 'either',
        'qualifying_hypotheses_required_for_pulse_consequence': True,
        'finite_cover_failures': EXPECTED_FAILURES,
        'failure_classification_is_separate': True,
        'all_previous_boundary_histories_allowed': True,
        'phase_archive': archive,
        'benchmark_prefix_check': benchmark,
        'maximum_phase_controls': maximum_controls,
        'summary': {
            'moduli_tested': 16775714, 'covered_moduli': 16775697,
            'cover_failures': 17, 'tested_even_phase_points': 246261907,
            'maximum_first_hit_phase': 120, 'maximum_certified_extinction_phase': 124,
            'selected_failure_rechecks': len(scan['failures']),
            'selected_delay_record_rechecks': len(scan['successive_delay_records']),
            'selected_maximum_phase_rechecks': len(maximum_controls),
            'full_phase_words_checked': len(phases),
        },
        'producer_rerun_by_this_validator': False,
        'raw_pulse_replay_performed': False,
        'floating_point_arithmetic_used': False,
        'historical_scan_or_test_suite_rerun': False,
        'cover_failure_interpreted_as_survival': False,
        'ordinary_lychrel_existence_asserted': False,
        'unrestricted_auxiliary_termination_asserted': False,
        'independent_full_scan_recorded_separately': True,
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2216,
        'preserved_unique_non_overview_paths': 2201,
        'source_sha256': {name: digest(name) for name in sources},
    }
    assert preserve(baseline) == 2216
    assert digest(BASELINE) == BASELINE_SHA
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], **report['summary']}))


if __name__ == '__main__':
    main()
