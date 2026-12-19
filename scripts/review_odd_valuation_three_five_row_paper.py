"""Source-bound composition review with explicitly disclosed overlapping authorship.

Read saved reports and check the new paper's joins. Do not reconstruct the
finite band here or represent this review as independent of its author.
"""
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
PAPER = 'docs/odd-valuation-three-five-row-research-continuation.md'
NOTE = 'docs/odd-valuation-three-five-row-paper-review.md'
SCRIPT = 'scripts/review_odd_valuation_three_five_row_paper.py'
REPORT = 'results/odd_valuation_three_five_row_paper_review.json'
FINITE_CERTIFICATE = 'results/odd_valuation_three_finite_remainder_certificate.json'
FINITE_REVIEW = 'results/odd_valuation_three_finite_remainder_validation.json'
REVIEWS = (
    'results/odd_valuation_three_exceptional_depth_validation.json',
    'results/odd_valuation_three_fourth_entry_center_filter_review.json',
    'results/odd_valuation_three_center_return_reduction_review.json',
    'results/odd_valuation_three_two_critical_encounter_review.json',
)


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def read(name):
    return json.loads((ROOT/name).read_text())


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    saved = read(BASELINE)
    assert preserve(saved) == 2300
    assert len(set(saved['inherited_non_overview_files_sha256']) | set(saved['new_files_sha256'])) == 2292


def verify_bindings(record):
    assert record['source_sha256']
    for name, expected in record['source_sha256'].items():
        assert digest(name) == expected, name
    return len(record['source_sha256'])


def scope():
    text = ' '.join((ROOT/PAPER).read_text().split())
    required = (
        'The actual sharp entry-time bound and general finite-center closure remain separate questions.',
        'It does not establish a second-site reset.',
        'Exactly one base in this class, base224691, has `Pre^4(P1)!=empty`.',
        'It is not a finite integer chain, and does not establish an actual five-map first entry.',
        'In the exceptional five-row regime, the existing argument only reduces the short-boundary possibilities to horizons four and five.',
        'Assume the four-row regime, its horizon-four boundary theorem, the center filter, exact stationary padding, and L>=3.',
        'They include an S occurrence at time zero.',
        'They do not exclude infinite trajectories that avoid S.',
        'All these results concern the auxiliary system.',
    )
    for statement in required:
        assert statement in text, statement
    return len(required)


def composition_controls():
    finite = read(FINITE_CERTIFICATE)
    bindings = verify_bindings(finite)
    assert len(finite['cases']) == 32
    assert finite['qualifying_stopping_root_parameters'] == [112345]
    assert sum(len(case['layers']) for case in finite['cases']) == 1402
    assert sum(layer['state_domain_records'] for case in finite['cases'] for layer in case['layers']) == 12723312
    assert 786425+8 == 786433
    assert all((value-1) % 8 == 0 for value in (1, 9, 17, 25, 786425, 786433))
    later = sorted({stop['m'] for case in finite['cases'] for stop in case['later_critical_stops']})
    assert later == [2889, 46089]
    assert all(gcd(4*m+9, 15) > 1 for m in later)

    records = [read(name) for name in REVIEWS]
    bindings += sum(verify_bindings(record) for record in records)
    exceptional, center, graph, encounter = records
    assert exceptional['status'] == 'exceptional_depth_products_and_complete_root_witness_independently_verified'
    assert exceptional['complete_P1_fourth_predecessor_nonempty'] is True
    assert exceptional['complete_P1_fifth_predecessor_empty'] is True
    assert exceptional['compared_complete_layers'] == 36 and exceptional['compared_complete_stacks'] == 29248
    assert exceptional['explicit_witness']['explicit_raw_row_columns_checked'] == 296616
    assert exceptional['actual_finite_Q_chain_asserted'] is False
    assert center['terminal_gate_and_language_equivalence_mathematically_reviewed'] is True
    assert center['base_224691_fourth_predecessor_extinction_assumed'] is False
    assert graph['cycle_implication_and_all_width_bounds_mathematically_reviewed'] is True
    assert graph['base224691_D4_hypotheses_assumed'] is False
    assert graph['complete_center_graph']['vertices'] == 73
    assert graph['complete_center_graph']['edges'] == []
    assert graph['complete_center_graph']['survive_horizon'] == 48
    assert sum(count for _, count in graph['complete_center_graph']['first_undefined_map_histogram']) == 25
    assert encounter['status'] == 'independent_two_critical_valuation_three_encounter_review_passed'
    assert encounter['unresolved_mathematical_gaps'] == []
    assert encounter['second_site_reset_asserted'] is False
    assert encounter['all_width_theorem_asserted'] is False

    density = Fraction(1, 192)-Fraction(321, 192*2**36)-Fraction(1, 2**18)-Fraction(1, 193)
    cutoff = Fraction(1, 16)-Fraction(772*138, 5*2**19)
    assert density > 0 and cutoff == Fraction(7163, 327680)
    cells = {h: set() for h in range(4)}
    for residue in range(13, 256, 32):
        for h in range(4):
            denominator = 4**(h+1)
            numerator = -3*pow(residue, -1, denominator) % denominator
            coefficient = numerator*(256//denominator)
            cells[h].add(coefficient)
            for left, right in ((44, 46), (210, 212)):
                assert coefficient+1 <= left or coefficient >= right
    assert cells == {0: {64}, 1: {16}, 2: {68, 196},
                     3: {17,49,81,113,145,177,209,241}}
    assert [k for k in range(8) if pow(6661, k, 32) == 13] == [7]
    assert Fraction(2220, 6661) > Fraction(1, 16)

    # Widths are affine pairs (coefficient of L, constant term).
    initial = (2, -1)
    residual_widths = {h: (initial[0]-2, initial[1]+h) for h in (4, 5)}
    assert residual_widths == {4: (0, 3), 5: (0, 4)}
    crossing_from_width_three = (2, -4)
    assert (crossing_from_width_three[0], crossing_from_width_three[1]+4) == (2, 0)
    assert (crossing_from_width_three[0], crossing_from_width_three[1]+5) == (2, 1)
    return dict(saved_source_bindings_checked=bindings, finite_band_layer_records_read=12723312,
                finite_band_layers_reconstructed_here=0,
                later_critical_stops_arithmetically_disqualified=later,
                short_boundary_residual_widths={'horizon_four': 3, 'horizon_five': 4},
                D4_width_three_return_horizon='2L', D5_extra_possible_horizon='2L+1',
                graph_depth_decrease='c=2L-4>0',
                graph_depth_bounds=['depth<=H+1+floor(n/c)', 'depth>=H+2 implies n>=2L+c*(depth-H-2)'],
                time_zero_prefixes_included=True, graph_universal_acyclicity_asserted=False,
                two_critical_density_margin=str(density), two_critical_cutoff_margin=str(cutoff),
                late_phase_cells={str(h): sorted(values) for h, values in cells.items()},
                late_phase_residue_cases=32, second_site_reset_inferred=False)


def main():
    preservation()
    checked_statements = scope()
    controls = composition_controls()
    sources = [BASELINE, PAPER, NOTE, SCRIPT, FINITE_CERTIFICATE, *REVIEWS,
               'docs/odd-valuation-three-finite-remainder.md',
               'docs/odd-valuation-three-exceptional-depth.md',
               'docs/odd-valuation-three-fourth-entry-center-filter.md',
               'docs/odd-valuation-three-fourth-entry-center-filter-review.md',
               'docs/odd-valuation-three-center-return-reduction.md',
               'docs/odd-valuation-three-center-return-reduction-review.md',
               'docs/odd-valuation-three-two-critical-encounter.md',
               'docs/odd-valuation-three-two-critical-encounter-review.md',
               'docs/odd-valuation-three-four-row-cutoff-review.md',
               'docs/odd-higher-valuation-short-entry-review.md',
               'scripts/validate_binary_guarded_returns.py']
    independent = dict(status='pending_at_this_review_generation',
                       report=FINITE_REVIEW, complete_reconstruction_rerun_here=False)
    if (ROOT/FINITE_REVIEW).exists():
        record = read(FINITE_REVIEW)
        assert record['status'] == 'finite_valuation_three_remainder_independently_reconstructed'
        assert record['blocking_findings'] == []
        assert record['compared_complete_layers'] == 1402
        assert record['compared_state_domain_records'] == 12723312
        verify_bindings(record)
        independent.update(status='saved_endpoint_reconstruction_passed_and_bound', report_sha256=digest(FINITE_REVIEW))
        sources.append(FINITE_REVIEW)
    result = dict(status='five_row_paper_mathematical_composition_review_passed',
                  baseline=BASELINE, baseline_sha256=BASELINE_SHA,
                  preserved_non_overview_direct_bindings=2300, preserved_unique_non_overview_paths=2292,
                  paper=PAPER, paper_sha256=digest(PAPER), review_note=NOTE,
                  mathematical_corrections_required=False, blocking_mathematical_findings=[],
                  reviewer_authored_finite_and_exceptional_packages=True,
                  separate_synthesis_composition_review=True,
                  independent_authorship_review_of_all_underlying_packages=False,
                  independent_finite_reconstruction=independent,
                  verified_scope_statements=checked_statements, composition_controls=controls,
                  suggested_nonblocking_clarification='Horizon five from width2L-1 leaves a width-four residual.',
                  publication_evidence_condition='Present-tense complete finite-band independent verification requires the endpoint report to pass.',
                  historical_producers_or_test_suites_rerun=False,
                  source_sha256={name: digest(name) for name in sources})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status=result['status'], paper_sha256=result['paper_sha256'],
                         finite_reconstruction_status=independent['status'], report_sha256=digest(REPORT))))


if __name__ == '__main__':
    main()
