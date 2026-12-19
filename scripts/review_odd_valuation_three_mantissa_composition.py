#!/usr/bin/env python3
"""Audit the frozen mantissa composition without replaying its raw products."""

from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = "results/valuation_three_selective_checkpoint_verification.json"
BASELINE_SHA = "cfaaf0cdcba8379a0cb61c042daca461ca140caa9c01930fa8e00b751b83a94f"
NOTE = "docs/odd-valuation-three-mantissa-composition-review.md"
REPORT = "results/odd_valuation_three_mantissa_composition_review.json"
CORE_HASHES = {
    "docs/odd-valuation-three-mantissa-extinction.md": "f21bd12b539bbf2847e3a08d3e905ab53db2641f0969c02b0e322f78f7d5c75b",
    "docs/odd-valuation-three-selective-research-continuation.md": "a29f86cef01ef39e2eabd3656c5bfe3eae5fe50073b262d25ea340370adee974",
    "results/odd_valuation_three_mantissa_extinction_certificate.json": "88d159f37a927ac424c46b88bd9ebba4014ac9b0b2f61ee5209f063b0d4d6852",
    "results/odd_valuation_three_mantissa_extinction_validation.json": "d5ae91af27af7d625639e19dc1737b5bb3c35cf91933366bd951dedfbdfc79f9",
}
CERTIFICATE, VALIDATION = list(CORE_HASHES)[2:]


def digest(path):
    return sha256((ROOT / path).read_bytes()).hexdigest()


def read(path):
    return json.loads((ROOT / path).read_text())


def add(a, b):
    return tuple(x+y for x,y in zip(a,b))


def sub(a, b):
    return tuple(x-y for x,y in zip(a,b))


def margin(name, expression, strict=True):
    slope, constant = expression
    at_lower = 7021*slope+constant
    assert slope >= 0 and (at_lower > 0 if strict else at_lower >= 0), (name, expression)
    return dict(name=name, slope=str(slope), constant=str(constant),
                at_N_7021=str(at_lower), strict=strict)


def reference_domain_proof():
    ranges = []
    for constant, multiplier in ((1,-1),(0,2),(1,-4),(-1,8),(3,-16)):
        values = [1024*constant+multiplier*x for x in (179,181)]
        ranges.append([min(values),max(values)])
    assert ranges == [[843,845],[358,362],[300,308],[408,424],[176,208]]
    class_bounds = {
        "B": ((F(3,4),F(5,4)),(F(1),F(-1)),(F(1,2),F(5,2))),
        "C": ((F(0),F(3)),(F(1,4),F(-5,4)),(F(0),F(2))),
        "D": ((F(1,4),F(3,4)),(F(1,2),F(-3,2)),(F(0),F(3))),
    }
    regions = [("early_even","B",(F(843,1024),F(0)),(F(1),F(-3))),
               ("early_odd","C",(F(0),F(6)),(F(181,2048),F(0)))]
    regions += [("window_"+str(j),kind,(F(lo,1024),F(0)),(F(hi,1024),F(0)))
                for j,(kind,(lo,hi)) in enumerate(zip("BDDDC",ranges))]
    records = []
    for name,kind,lower,upper in regions:
        class_low,class_high,offset = class_bounds[kind]
        records += [margin(name+"_class_lower",sub(lower,class_low)),
                    margin(name+"_class_upper",sub(class_high,upper)),
                    margin(name+"_normalized_lower",sub(sub(lower,offset),(F(0),F(1)))),
                    margin(name+"_normalized_upper",sub((F(1,2),F(-11,2)),sub(upper,offset)),
                           strict=name != "early_even")]
    records += [margin("critical_not_root",(F(1,4),F(-13,4))),
                margin("earlier_unreduced_root_gap",(F(662,1024),F(-5)))]
    root = (F(1,2),F(5,2))
    for j,(lo,hi) in enumerate(ranges):
        expression = sub((F(lo,1024),F(0)),root) if j == 0 else sub(root,(F(hi,1024),F(0)))
        records.append(margin("window_"+str(j)+"_not_root",expression))
    assert 1024*(3*4**4) < 179*7021
    return dict(domain="Every N>=7021 satisfying the stated rational ratio; no upper bound",
                window_ranges_times_1024=ranges, window_classes="BDDDC",
                affine_certificates=records, first_postcritical_root_difference=-1,
                t_at_least=5)


def size_and_selection_proof():
    assert F(3072,181)>16 and F(3072,179)<64
    assert 1<F(192,181)<F(192,179)<4
    assert F(181,179)<4
    assert 128*F(179,1024)-22 == 23-128*F(181,1024) == F(3,8)
    initial_margin = 16*4**5-(432*5+141)
    assert initial_margin>0
    # 4*(432*t+141) - (432*(t+1)+141) = 1296*t-9.
    assert 1296*5-9>0
    lower = (F(44,8),F(-661,8))
    upper = (F(76,8),F(323,8))
    assert lower == (F(3,8)*36-8,F(3,8)*105-122)
    assert upper == (F(3,8)*36-4,F(3,8)*105+1)
    assert all(61*a+b>0 and a>0 for a,b in (lower,upper))
    assert 7021%32==13 and pow(7,4,32)==1
    return dict(size_induction_base_t=5, size_induction_initial_margin=initial_margin,
                induction_step_margin="1296*t-9>0", band_ratio_margin="3/8",
                incoming_memory="S=12*t+1>=61", mantissa_interval=["192/181","192/179"],
                selected_t_unique=True, family_valuation_three_residue=13,
                irrational_positive_orbit_and_infinitely_many_tail_visits="Written proof reviewed in "+NOTE,
                bounded_census_used_as_infinitude_proof=False)


def verify_saved_controls():
    certificate, validation = read(CERTIFICATE), read(VALIDATION)
    bindings = 0
    for data in (certificate,validation):
        for path, expected in data["source_sha256"].items():
            assert digest(path)==expected, path
            bindings += 1
    assert validation["certificate_sha256"]==digest(CERTIFICATE)
    assert certificate["selected_exponents"]==validation["selected_exponents"]
    assert [row["k"] for row in certificate["selected_exponents"]]==[167,276,398,507,616,738,847,969]
    selected_checks = []
    for row in certificate["selected_exponents"]:
        k,t = row["k"],row["t"]
        N,q=7**(4*k+1)*17*59,3*4**t
        assert N.bit_length()==row["N_bits"]
        assert 179*N<=1024*q<=181*N
        assert 4**(t+2)<=N<4**(t+3)
        assert 179*N<=192*4**(t+2)<=181*N
        selected_checks.append(dict(k=k,t=t,N_bits=N.bit_length()))
    controls = []
    assert len(certificate["controls"])==len(validation["controls"])==4
    for authored,reconstructed in zip(certificate["controls"],validation["controls"]):
        assert authored["layers"]==reconstructed["layers"]
        assert authored["exact_first_empty_phase"]==reconstructed["exact_first_empty_phase"]
        k,t=authored["k"],authored["t"]
        assert (k,t)==(reconstructed["k"],reconstructed["t"])
        N,q,S=7021*2401**k,3*4**t,12*t+1
        assert int(authored["N"])==N and int(authored["stationary_pair_count"])==696*7**(4*k)
        assert int(authored["base"])==(N-7)//2
        for key,value in (("size_margin",N-36*S-105),("lower_band_margin",128*q-22*N-8*S-122),
                          ("upper_band_margin",23*N-4*S+1-128*q)):
            assert int(authored[key])==value and value>0
        assert authored["window_coordinates"]==list(map(str,(N-q,2*q,N-4*q,8*q-N,3*N-16*q)))
        assert authored["incoming_memory_budget"]==S and authored["window_start"]==2*t+2
        assert authored["extinction_bound"]==2*t+6
        layers=authored["layers"]
        assert [row["phase"] for row in layers]==list(range(2,2+len(layers)))
        assert all(row["count"]>0 for row in layers[:-1]) and layers[-1]["count"]==0
        assert layers[-1]["phase"]<=2*t+6
        assert len(reconstructed["raw_stack_layer_counts"])==len(layers)
        assert reconstructed["raw_stack_layer_counts"][0]==8
        assert reconstructed["raw_stack_layer_counts"][-1]==0
        assert reconstructed["raw_row_columns"]==2*(len(layers)-1)
        controls.append(dict(k=k,t=t,saved_frontiers=len(layers),
                             first_empty_phase=layers[-1]["phase"],
                             saved_raw_row_columns=reconstructed["raw_row_columns"]))
    assert validation["summary"]==dict(complete_tail_controls=4,normalized_frontiers_compared=15192,
        raw_row_columns=30376,maximum_raw_stack_frontier=16,selection_parameters=1001,
        selected_parameters=8,mutation_rejections=4)
    assert sum(row["saved_frontiers"] for row in controls)==15192
    assert sum(row["saved_raw_row_columns"] for row in controls)==30376
    assert validation["mutation_rejections"]==["missing_control","changed_frontier","wrong_first_empty","false_uniform_scope"]
    assert certificate["minimum_initial_width_for_selected_family"]=="2L"
    assert certificate["all_width_growth_bound_for_selected_family"]=="n>=2L+(2L-3)*(d-1)"
    assert certificate["conditional_first_entry_bound_for_selected_family"]==3
    for flag in ("all_family_members_claimed_selected","all_valuation_three_P1_double_extinction_asserted",
                 "ordinary_lychrel_construction_asserted","arbitrary_auxiliary_termination_asserted",
                 "finite_controls_used_as_infinitude_or_all_width_proof"):
        assert certificate[flag] is False
    return dict(source_bindings_checked=bindings, saved_selected_integers_checked=selected_checks,
                saved_control_stream_comparisons=controls, new_complete_raw_replay_performed=False,
                new_selection_census_performed=False, full_stationary_roots_enumerated=False)


def paper_other_results():
    memory=read("results/odd_valuation_three_exceptional_memory_review.json")
    terminal=read("results/odd_valuation_three_terminal_row_obstruction.json")
    assert memory["status"]=="independent_mathematical_review_passed"
    assert not memory["unresolved_mathematical_gaps"]
    assert memory["author_saved_control_counts"]==dict(affine_prefix_layers=3,affine_prefix_raw_rows=16,
        affine_prefix_edges=24,potential_inequalities=16,centered_recurrence_identities=96,
        unit_congruence_controls=20,complete_return_negative_controls=5)
    survivor=terminal["root_survivor"]
    assert survivor["complete_root_predecessor_depth"]==3 and survivor["first_root_relative_phase"]==15
    assert survivor["final_outer_memory"]==-13 and survivor["affected_literal_raw_columns_verified"]==54
    assert survivor["full_root_reachability_imported_from_frozen_validation"] is True
    gap=terminal["base3507_fourth_row_terminal_gap"]
    assert gap["frozen_complete_frontier_raw_stacks"]==128 and gap["extinction_relative_boundary"]==11
    local=terminal["unbounded_four_row_local_survivor"]
    assert len(local["verified_affine_raw_edges"])==56 and len(local["stationary_reference_columns"])==14
    for flag in ("root_reachability_of_incoming_stack_asserted","full_word_predecessor_survival_asserted",
                 "finite_center_realizability_asserted"):
        assert local[flag] is False
    for data in (memory,terminal):
        for path,expected in data["source_sha256"].items():
            assert digest(path)==expected,path
    return dict(general_memory_scope_matches_review=True, terminal_package_scope_matches_paper=True,
                separate_package_source_bindings_checked=sum(len(x["source_sha256"]) for x in (memory,terminal)),
                historical_terminal_frontier_replayed=False)


def main():
    assert digest(BASELINE)==BASELINE_SHA
    baseline=read(BASELINE)
    assert preserve(baseline)==2281
    inherited=set(baseline["inherited_non_overview_files_sha256"])|set(baseline["new_files_sha256"])
    assert len(inherited)==2273
    for path,expected in CORE_HASHES.items():
        assert digest(path)==expected,path
    source_paths=[BASELINE,NOTE,"scripts/review_odd_valuation_three_mantissa_composition.py",*CORE_HASHES,
        "docs/odd-valuation-three-local-windows.md","docs/odd-valuation-three-memory-window.md",
        "docs/odd-valuation-three-local-memory-mathematical-review.md",
        "docs/odd-higher-valuation-arithmetic-pulse-obstructions.md",
        "docs/odd-higher-valuation-arithmetic-pulse-obstructions-review.md",
        "docs/odd-higher-valuation-short-entry-review.md","docs/odd-interval-centers.md",
        "docs/odd-interval-pulses.md","docs/auxiliary-stationary-rays.md",
        "docs/odd-valuation-three-exceptional-memory-review.md",
        "results/odd_valuation_three_exceptional_memory_review.json",
        "docs/odd-valuation-three-terminal-row-obstruction.md",
        "results/odd_valuation_three_terminal_row_obstruction.json"]
    result=dict(status="independent_mantissa_infinitude_to_growth_and_paper_review_passed",
        blocking_findings=[],source_corrections_required=False,
        baseline=BASELINE,baseline_sha256=BASELINE_SHA,
        preserved_non_overview_direct_bindings=2281,preserved_unique_non_overview_paths=2273,
        independent_reference_domain_audit=reference_domain_proof(),
        independent_size_and_selection_audit=size_and_selection_proof(),
        saved_controls_audit=verify_saved_controls(),paper_other_results_audit=paper_other_results(),
        mathematical_composition_review={
            "arithmetic_family_qualification":"passed","all_earlier_root_exclusion":"passed",
            "entire_interior_reference_segment":"passed","all_history_memory_band_application":"passed",
            "irrational_positive_orbit_infinitude":"passed","unrestricted_prefix_exclusion":"passed",
            "boundary_reflection_and_all_entry_horizons":"passed","actual_empty_center_parity":"passed",
            "minimum_width_attained_at_time_zero":"passed","actual_residual_padding_and_width_induction":"passed",
            "mixed_compatible_growth_cycle_exclusion":"passed","paper_scope_and_evidence_boundaries":"passed"},
        independent_end_to_end_composition_review=True,paper_scope_review_passed=True,
        old_producers_or_validators_rerun=False,reviewed_sources_or_reports_modified=False,
        proof_assistant_formalization_asserted=False,ordinary_lychrel_construction_asserted=False,
        arbitrary_auxiliary_termination_asserted=False,
        source_sha256={path:digest(path) for path in source_paths})
    assert preserve(baseline)==2281
    (ROOT/REPORT).write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print(json.dumps(dict(status=result["status"],blocking_findings=[],
        preserved_bindings=2281,preserved_paths=2273,
        reference_affine_margins=len(result["independent_reference_domain_audit"]["affine_certificates"]),
        saved_frontiers_compared=15192,complete_raw_replay_performed=False),sort_keys=True))


if __name__=="__main__":
    main()
