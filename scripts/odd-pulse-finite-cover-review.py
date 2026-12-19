"""Reproduce and compare the independent radial finite cover exactly."""
from array import array
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import ceil, floor, gcd
from pathlib import Path
import gzip
import json
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/residual_pulse_checkpoint_verification.json'
BASELINE_SHA = 'b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84'
NOTE = 'docs/odd-pulse-finite-cover-review.md'
SCRIPT = 'scripts/odd-pulse-finite-cover-review.py'
CPP = 'scripts/odd-pulse-finite-cover-review.cpp'
REPORT = 'results/odd-pulse-finite-cover-review.json'
STREAM = 'results/odd-pulse-finite-cover-phases.u16.gz'
PRODUCER_REPORT = 'results/odd-pulse-finite-cover-scan.json'
FIRST, LIMIT, LAST_PHASE = 24037, 2 ** 28, 3998


def digest(path):
    return sha256((ROOT / path).read_bytes()).hexdigest()


def preserve_baseline():
    assert digest(BASELINE) == BASELINE_SHA
    data = json.loads((ROOT / BASELINE).read_text())
    bindings = []
    for key, value in data.items():
        if key.endswith('_sha256') and isinstance(value, dict) and key != 'overview_documents_sha256':
            bindings.extend(value.items())
    for key in ('baseline', 'paper', 'integration_audit'):
        bindings.append((data[key], data[key + '_sha256']))
    assert len(bindings) == 2216 and len({p for p, _ in bindings}) == 2201
    for path, expected in bindings:
        assert digest(path) == expected, path


def fraction_first_hit(N):
    """Use exact Fraction endpoints and modular exponentiation independently."""
    m = (N - 9) // 4
    last_tested = 0
    for t in range(2, LAST_PHASE + 1, 2):
        S = 2 * t - 3 + 4 * ((t - 2) // 3)
        if m < 9 * S + 24:
            return 0, last_tested
        last_tested = t
        w = -3 * pow(4, (t - 2) // 2, N) % N
        lower, upper = Fraction(7 * m + S - 6, 16), Fraction(23 * m - S - 12, 32)
        for coordinate in (w, -w % N):
            for shift in (2, 2 * m + 6):
                if lower <= coordinate - shift <= upper:
                    return t, last_tested
    return 0, last_tested


def endpoint_controls():
    checked = 0
    for N, t in ((24037, 2), (24037, 12), (28197, 234),
                  (617093, 3998), (192180821, 120), (268435445, 3998)):
        m = (N - 9) // 4
        S = 2 * t - 3 + 4 * ((t - 2) // 3)
        assert m >= 9 * S + 24
        left, right = Fraction(7 * m + S - 6, 16), Fraction(23 * m - S - 12, 32)
        low, high = ceil(left), floor(right)
        assert low == (7 * m + S + 9) // 16
        assert high == (23 * m - S - 12) // 32
        for shift in (2, 2 * m + 6):
            for r in (low - 1, low, low + 1, high - 1, high, high + 1):
                for sign in (1, -1):
                    w = sign * (r + shift) % N
                    radial = any(low <= u - v <= high for u in (w, -w % N)
                                 for v in (2, 2 * m + 6))
                    rational = any(left <= u - v <= right for u in (w, -w % N)
                                   for v in (2, 2 * m + 6))
                    assert radial == rational
                    checked += 1
        # Both representatives 0 and N lie outside all positive bands.
        for w in (0, N):
            assert not any(low <= w - shift <= high for shift in (2, 2 * m + 6))
    return checked


def main():
    preserve_baseline()
    with tempfile.TemporaryDirectory(prefix='odd-pulse-finite-cover-review-') as temporary:
        directory = Path(temporary)
        executable = directory / 'review'
        command = ['g++', '-std=c++17', '-O2', '-Wall', '-Wextra', '-Wconversion',
                   '-pedantic', str(ROOT / CPP), '-o', str(executable)]
        subprocess.run(command, check=True, capture_output=True, text=True)
        hit_path, failure_path, summary_path = (directory / name for name in ('phases.u16', 'failures.txt', 'scan.json'))
        process = subprocess.run([str(executable), str(hit_path), str(failure_path), str(summary_path)],
                                 check=True, capture_output=True, text=True)
        independent_bytes = hit_path.read_bytes()
        independent = json.loads(summary_path.read_text())
        failures = list(map(int, failure_path.read_text().split()))
    producer_bytes = gzip.decompress((ROOT / STREAM).read_bytes())
    assert independent_bytes == producer_bytes
    assert len(independent_bytes) == 33551428
    phases = array('H')
    phases.frombytes(independent_bytes)
    if sys.byteorder != 'little':
        phases.byteswap()
    assert len(phases) == 16775714 == (LIMIT - 1 - FIRST) // 16 + 1
    assert FIRST + 16 * (len(phases) - 1) == 268435445
    assert all(t == 0 or 2 <= t <= LAST_PHASE and t % 2 == 0 for t in phases)
    histogram = {str(k): v for k, v in sorted(Counter(phases).items())}
    assert histogram == independent['histogram']
    assert sum(phases) == independent['sum_first_hit_phases'] == 492473576
    assert max(phases) == independent['maximum_first_hit_phase'] == 120
    assert [FIRST + 16 * i for i, t in enumerate(phases) if t == 0] == failures
    producer = json.loads((ROOT / PRODUCER_REPORT).read_text())
    assert producer['moduli_tested'] == len(phases)
    assert producer['covered_moduli'] == len(phases) - len(failures) == 16775697
    assert producer['cover_failures'] == len(failures) == 17
    assert producer['first_hit_phase_histogram'] == {k: v for k, v in histogram.items() if k != '0'}
    assert [row['N'] for row in producer['failures']] == failures
    selected = {FIRST, FIRST + 16, FIRST + 16 * (len(phases) - 1), *failures}
    selected.update(row['N'] for row in producer['successive_delay_records'])
    selected.update(FIRST + 16 * i for i, t in enumerate(phases) if t >= 110)
    rational_controls = []
    last_by_failure = {}
    for N in sorted(selected):
        phase, last = fraction_first_hit(N)
        assert phase == phases[(N - FIRST) // 16]
        rational_controls.append({'N': N, 'first_hit_phase': phase, 'last_tested_phase': last})
        if phase == 0:
            last_by_failure[N] = last
    for row in producer['failures']:
        assert row['last_tested_phase'] == last_by_failure[row['N']]
    tested_phases = sum(phases) // 2 + sum(last_by_failure.values()) // 2
    assert tested_phases == producer['tested_even_phase_points'] == 246261907
    exclusions = []
    for N in failures:
        divisor = gcd(N, 30)
        if divisor > 1:
            exclusions.append({'N': N, 'gcd_with_30': divisor})
        else:
            assert N == 617093 == 43 * 113 * 127
            assert N % 43 == 0 and pow(-2, 7, 43) == 1 and (-2) % 43 != 1
            assert all(43 % p for p in range(2, 7))
            exclusions.append({'N': N, 'prime_divisor': 43, 'local_order_of_minus_two': 7,
                               'minus_one_absent_from_local_generated_subgroup': True})
    endpoint_count = endpoint_controls()
    maximum_N, maximum_memory = 268435445, 13321
    maximum_m = (maximum_N - 9) // 4
    bounds = {'four_times_coordinate': 4 * (maximum_N - 1),
              'radial_ceiling_numerator': 7 * maximum_m + maximum_memory + 9,
              'radial_floor_numerator_upper_bound': 23 * maximum_m,
              'local_size_rhs': 9 * maximum_memory + 24,
              'sum_phase_upper_bound': len(phases) * LAST_PHASE}
    assert all(0 <= value < 2 ** 63 for value in bounds.values())
    assert 3998 + 4 <= 4006 - 3 and 120 + 4 < 4006 - 3
    sources = (NOTE, SCRIPT, CPP, BASELINE,
               'docs/odd-pulse-finite-cover-scan.md', 'scripts/odd-pulse-finite-cover-scan.cpp',
               PRODUCER_REPORT, STREAM,
               'docs/odd-pulse-short-memory-fatal-words.md',
               'docs/odd-pulse-short-memory-fatal-words-review.md',
               'docs/odd-pulse-adaptive-memory-half-character.md',
               'docs/odd-pulse-budget-memory-review-half.md',
               'docs/odd-pulse-residual-arithmetic.md',
               'docs/odd-pulse-residual-arithmetic-review.md',
               'docs/odd-pulse-critical-root-cocycle.md')
    report = {'status': 'independent_complete_finite_cover_and_odd_root_closure_review_passed',
              'blocking_findings': [], 'independent_scan': independent,
              'full_phase_stream_byte_comparison': True,
              'phase_stream_bytes': len(independent_bytes),
              'phase_stream_sha256': sha256(independent_bytes).hexdigest(),
              'producer_phase_points_independently_reconstructed': tested_phases,
              'fraction_endpoint_controls': endpoint_count,
              'selected_modular_power_recomputations': rational_controls,
              'all_failed_moduli_excluded': exclusions,
              'integer_arithmetic_bounds': bounds,
              'compiler_command': ['g++', '-std=c++17', '-O2', '-Wall', '-Wextra', '-Wconversion', '-pedantic', CPP],
              'independent_run_stdout': process.stdout.strip(),
              'baseline_sha256': BASELINE_SHA,
              'preserved_non_overview_direct_bindings': 2216,
              'preserved_unique_non_overview_paths': 2201,
              'qualifying_odd_root_class_closed_by_frozen_composition': True,
              'even_root_low_order_classification_asserted': False,
              'ordinary_lychrel_existence_asserted': False,
              'historical_test_suites_or_raw_replays_run': False,
              'proof_assistant_formalization_asserted': False,
              'source_sha256': {p: digest(p) for p in sources}}
    preserve_baseline()
    (ROOT / REPORT).write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'status': report['status'], 'moduli': len(phases),
                      'full_stream_matches': True, 'excluded_failures': len(exclusions),
                      'fraction_endpoint_controls': endpoint_count,
                      'selected_power_controls': len(rational_controls)}))


if __name__ == '__main__':
    main()
