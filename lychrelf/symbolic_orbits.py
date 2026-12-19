"""Explore reverse-and-add directly on affine run-length templates.

``explore_affine_orbit`` accepts one canonical most-first RLE word with
lengths ``initial_lengths + m * growth_per_cycle`` for every integer m >= 0.
Only the three short words at m = 0, 1, 2 are materialized at each step.
They suggest a successor; exact rational polynomial equality, never the
samples alone, authorizes an edge. Every reached template is also checked
for nonpalindromicity throughout its entire parameter domain.

A repeated shape with lengths shifted by s times the common slopes proves
a recurrence m -> m+s. The returned ``proposal`` rescales those slopes by s
and is independently checked by ``verify_affine_family``. This certificate
alone covers the cycle at original parameters m=s*z. The universal edge,
nonpalindrome, and recurrence witnesses additionally cover every m >= 0,
including other residues and the symbolic preperiod. An individual integer
seed can be bound separately with ``proofs.certify_seed`` and the proposal.

This is a deliberately restricted, exact discovery procedure, not a
complete decision method. Changing run shapes, decreasing lengths,
non-affine successors, or one possible future palindrome stop the search.
No domain splitting or parameter-origin shift is attempted. A failure says
that this starting template was not certified, not that its m=0 seed is
non-Lychrel. Work depends on template sample sizes and ``max_steps``; very
large input run lengths still require correspondingly large samples.
"""

from .certificates import (
    _add_term,
    _integer,
    _nonpalindrome,
    _serialized,
    _word_polynomial,
    verify_affine_family,
)
from .core import reverse_add
from .patterns import run_length


_FIELDS = ("digits_most_first", "initial_lengths", "growth_per_cycle")


def _invalid_phase(base: int, phase: object) -> str | None:
    """Validate before any expansion, polynomial computation, or indexing."""
    if not isinstance(phase, dict):
        return "invalid_phase: expected a dictionary"
    if "phase" in phase and (not _integer(phase["phase"]) or phase["phase"] != 0):
        return "invalid_phase_index: the initial phase index must be zero"
    if any(not isinstance(phase.get(field), list) for field in _FIELDS):
        return "invalid_phase_fields: expected three lists"
    digits, initial, growth = (phase[field] for field in _FIELDS)
    if not digits or len(digits) != len(initial) or len(digits) != len(growth):
        return "invalid_run_lengths: lists must be nonempty and equally sized"
    if any(not _integer(digit) or not 0 <= digit < base for digit in digits):
        return "invalid_run_digit"
    if digits[0] == 0:
        return "invalid_leading_zero"
    if any(left == right for left, right in zip(digits, digits[1:])):
        return "invalid_noncanonical_runs: neighboring digits must differ"
    if any(not _integer(length) or length < 1 for length in initial):
        return "invalid_initial_length: expected positive integers"
    if any(not _integer(delta) or delta < 0 for delta in growth):
        return "invalid_growth: expected nonnegative integers"
    return None


def _copy_phase(phase: dict, index: int, stride: int = 1) -> dict:
    """Copy the mathematical data and give it a local phase index."""
    return {
        "phase": index,
        "digits_most_first": list(phase["digits_most_first"]),
        "initial_lengths": list(phase["initial_lengths"]),
        "growth_per_cycle": [stride * delta for delta in phase["growth_per_cycle"]],
    }


def _sample_successor(base: int, phase: dict) -> tuple[dict | None, dict]:
    """Infer one successor, returning compact samples even when fitting fails."""
    digits, initial, growth = (phase[field] for field in _FIELDS)
    samples = []
    for parameter in range(3):
        most_first = tuple(digit for digit, length, delta in zip(digits, initial, growth)
                           for _ in range(length + parameter * delta))
        runs = run_length(reverse_add(most_first[::-1], base).result)
        samples.append({"parameter": parameter,
                        "digits_most_first": [digit for digit, _ in runs],
                        "lengths": [length for _, length in runs]})
    evidence = {"parameters": [0, 1, 2], "successor_samples": samples,
                "fit_verified": False, "samples_are_a_proof": False}
    if any(sample["digits_most_first"] != samples[0]["digits_most_first"]
           for sample in samples[1:]):
        evidence["reason"] = "successor_run_shape_changes_in_samples"
        return None, evidence
    a, b, c = (sample["lengths"] for sample in samples)
    delta = [second - first for first, second in zip(a, b)]
    if any(change < 0 for change in delta):
        evidence["reason"] = "successor_has_negative_run_growth"
        return None, evidence
    if any(third != first + 2 * change for first, change, third in zip(a, delta, c)):
        evidence["reason"] = "successor_lengths_are_not_affine_in_samples"
        return None, evidence
    evidence["fit_verified"] = True
    return {"digits_most_first": list(samples[0]["digits_most_first"]),
            "initial_lengths": list(a), "growth_per_cycle": delta}, evidence


def _transition_witness(base: int, predecessor: dict, successor: dict) -> dict:
    """Check a proposed edge coefficient by coefficient over the rationals."""
    digits, initial, growth = (predecessor[field] for field in _FIELDS)
    polynomial = _word_polynomial(base, digits, initial, growth)
    reversal = _word_polynomial(base, digits, initial, growth, reverse=True)
    successor_polynomial = _word_polynomial(base, *(successor[field] for field in _FIELDS))
    difference = dict(polynomial)
    for power, coefficient in reversal.items():
        _add_term(difference, power, coefficient)
    for power, coefficient in successor_polynomial.items():
        _add_term(difference, power, -coefficient)
    return {"polynomial": _serialized(polynomial),
            "reverse_polynomial": _serialized(reversal),
            "successor_polynomial": _serialized(successor_polynomial),
            "transition_difference": _serialized(difference),
            "transition_verified": not difference}


def _parameter_shift(earlier: dict, later: dict) -> int | None:
    """Return s >= 1 precisely when later(m) = earlier(m+s) as RLE."""
    if (earlier["digits_most_first"] != later["digits_most_first"] or
            earlier["growth_per_cycle"] != later["growth_per_cycle"]):
        return None
    shift = None
    for first, last, delta in zip(earlier["initial_lengths"], later["initial_lengths"],
                                   earlier["growth_per_cycle"]):
        difference = last - first
        if not delta:
            if difference:
                return None
            continue
        quotient, remainder = divmod(difference, delta)
        if remainder or quotient < 1 or (shift is not None and quotient != shift):
            return None
        shift = quotient
    return shift  # No growth cannot witness an infinite growing family.


def explore_affine_orbit(base: int, initial_phase: dict, max_steps: int = 100) -> dict:
    """Seek a universally nonpalindromic affine orbit with a growing recurrence.

    Inputs use the ``verify_affine_family`` phase schema. The optional initial
    ``phase`` must be zero. All run lengths must stay positive: initial
    lengths >= 1 and slopes >= 0. Constant templates are accepted but cannot
    establish a growing recurrence. ``max_steps`` is a nonnegative integer.
    Invalid input and unmet proof obligations return ``not_verified`` with
    ``reason`` and ``failed_step``; none of them imply a scalar-seed result.

    On success, ``symbolic_phases`` includes the terminal shifted copy,
    ``transition_checks`` gives every exact edge, ``phase_checks`` gives
    every universal nonpalindrome check, and ``recurrence`` gives the exact
    parameter shift. ``symbolic_prefix`` excludes the first cycle phase;
    its transition witnesses include the edge entering that phase. The
    independently verified ``cycle_certificate`` and compatible ``proposal``
    use a cycle parameter z with original m = parameter_stride*z.
    """
    report = {
        "status": "not_verified",
        "method": "sample_proposal_with_exact_rational_polynomial_edges",
        "scope": "starting_affine_template_and_all_parameters",
        "parameter": "integer m >= 0; q = base**m",
        "seed_prefix_verified": False,
        "starting_template_verified": False,
        "formal_proof_kernel": False,
        "steps_verified": 0,
        "symbolic_phases": [],
        "phase_checks": [],
        "transition_checks": [],
    }

    def failure(reason: str, step: int, **details: object) -> dict:
        report.update(reason=reason, failed_step=step, **details)
        return report

    if not _integer(base) or base < 2:
        return failure("invalid_base: expected an integer at least 2", 0)
    report["base"] = base
    if not _integer(max_steps) or max_steps < 0:
        return failure("invalid_max_steps: expected a nonnegative integer", 0)
    report["max_steps"] = max_steps
    reason = _invalid_phase(base, initial_phase)
    if reason:
        return failure(reason, 0)

    phases = report["symbolic_phases"]
    phases.append(_copy_phase(initial_phase, 0))
    seen: dict[tuple, list[int]] = {}
    for step in range(max_steps + 1):
        phase = phases[-1]
        nonpalindrome = _nonpalindrome(*(phase[field] for field in _FIELDS))
        report["phase_checks"].append({"step": step, "nonpalindrome": nonpalindrome})
        if not nonpalindrome["verified"]:
            return failure("phase_can_be_palindrome", step,
                           palindromic_parameter=nonpalindrome["palindromic_parameter"])

        signature = (tuple(phase["digits_most_first"]), tuple(phase["growth_per_cycle"]))
        for start in seen.get(signature, []):
            stride = _parameter_shift(phases[start], phase)
            if stride is None:
                continue
            cycle = [_copy_phase(p, index, stride)
                     for index, p in enumerate(phases[start:step])]
            proposal = {"start_step": start, "period": step - start, "phases": cycle}
            certificate = verify_affine_family(base, cycle)
            report.update(proposal=proposal, parameter_stride=stride,
                          cycle_certificate=certificate)
            if certificate["status"] != "verified_symbolic_family":
                return failure("cycle_recertification_failed", step)
            report.update(
                status="verified_symbolic_orbit",
                reason="Exact universal edges, nonpalindrome checks, and a positive parameter-shift recurrence certify the starting template.",
                starting_template_verified=True,
                symbolic_prefix=[_copy_phase(p, index) for index, p in enumerate(phases[:start])],
                prefix_transition_checks=report["transition_checks"][:start],
                prefix_universal_nonpalindrome_verified=True,
                cycle_parameter="integer z >= 0; original m = parameter_stride*z",
                recurrence={"verified": True, "start_step": start, "end_step": step,
                            "parameter_shift": stride,
                            "identity": "F_end(m) = F_start(m + parameter_shift) for every integer m >= 0",
                            "earlier_initial_lengths": list(phases[start]["initial_lengths"]),
                            "later_initial_lengths": list(phase["initial_lengths"]),
                            "common_growth": list(phase["growth_per_cycle"])},
            )
            return report
        seen.setdefault(signature, []).append(step)
        if step == max_steps:
            return failure("step_limit_reached", step)

        successor, samples = _sample_successor(base, phase)
        if successor is None:
            return failure(samples["reason"], step, failed_successor_step=step + 1,
                           failed_sample_fit=samples)
        witness = {"from_step": step, "to_step": step + 1, "sample_fit": samples,
                   **_transition_witness(base, phase, successor)}
        report["transition_checks"].append(witness)
        if not witness["transition_verified"]:
            return failure("reverse_add_polynomial_identity_failed", step,
                           proposed_successor=successor)
        report["steps_verified"] += 1
        phases.append(_copy_phase(successor, step + 1))

    raise AssertionError("the bounded exploration loop must return")
