"""Exact, conservative grouping of certified affine run-length families.

Two families are grouped only when their complete canonical run templates
agree under a phase rotation and a single integer parameter shift. Rotation
across the cycle boundary advances the reference parameter by one. The
comparison proves equality of orbit tails, not equality of their finite
prefixes. Different periods and parameter rescalings remain separate.
"""

from copy import deepcopy

from .certificates import verify_affine_family
from .proofs import certify_seed


def _witness(reference: list[dict], candidate: list[dict]) -> dict | None:
    """Compare already validated canonical templates using exact integers."""
    period = len(reference)
    if len(candidate) != period:
        return None
    for rotation in range(period):
        shift = None
        matches = True
        for j, phase in enumerate(candidate):
            wrap, i = divmod(j + rotation, period)
            other = reference[i]
            if (phase["digits_most_first"] != other["digits_most_first"]
                    or phase["growth_per_cycle"] != other["growth_per_cycle"]):
                matches = False
                break
            for actual, initial, slope in zip(
                phase["initial_lengths"], other["initial_lengths"],
                other["growth_per_cycle"]
            ):
                difference = actual - initial - wrap * slope
                if slope == 0:
                    if difference != 0:
                        matches = False
                        break
                else:
                    quotient, remainder = divmod(difference, slope)
                    if remainder or (shift is not None and quotient != shift):
                        matches = False
                        break
                    shift = quotient
            if not matches:
                break
        # Symbolic validation requires at least one growing run, so a
        # successful comparison determines the integer shift uniquely.
        if matches and shift is not None:
            return {
                "rotation": rotation,
                "parameter_shift": shift,
                "iteration_shift": period * shift + rotation,
                "candidate_parameter_min": max(0, -shift),
                "identity": (
                    "candidate[j](m) = reference[(j+r) mod p]"
                    "(m + k + floor((j+r)/p)); r=rotation, k=parameter_shift"
                ),
                "phase_map": [
                    {"candidate_phase": j,
                     "reference_phase": (j + rotation) % period,
                     "reference_parameter_offset": shift + (j + rotation) // period}
                    for j in range(period)
                ],
            }
    return None


def equivalence_witness(base: int, reference: list[dict],
                        candidate: list[dict]) -> dict | None:
    """Return an exact tail-equivalence witness, or None.

    Both input families are independently symbolically checked in ``base``.
    The witness applies to every integer candidate parameter m at least
    ``candidate_parameter_min``. None means this restricted relation was
    not established; it is not a proof of disjoint orbit sets.
    """
    for phases in (reference, candidate):
        if verify_affine_family(base, phases)["status"] != "verified_symbolic_family":
            return None
    return _witness(reference, candidate)


def classify_scan(report: dict) -> dict:
    """Group proved rows from a single scan or a multibase study report.

    Only rows in ``proved`` with status ``proved_by_symbolic_family`` are
    considered. Their family identities and complete seed entry paths are
    recomputed, so changing a saved status or certificate cannot promote an
    unproved row. Each accepted member has a full exact transformation to
    its group's representative. Input dictionaries are never modified.
    """
    if not isinstance(report, dict):
        raise TypeError("report must be a dictionary")
    blocks = report.get("bases", [report])
    if not isinstance(blocks, list) or any(not isinstance(block, dict) for block in blocks):
        raise ValueError("bases must be a list of scan dictionaries")

    accepted = []
    rejected = []
    claimed = 0
    ignored = 0
    for block in blocks:
        base = block.get("base")
        rows = block.get("proved", [])
        if not isinstance(rows, list):
            raise ValueError("proved must be a list")
        for row in rows:
            if not isinstance(row, dict) or row.get("status") != "proved_by_symbolic_family":
                ignored += 1
                continue
            claimed += 1
            seed = row.get("seed_decimal")
            pattern = row.get("pattern")
            try:
                if not isinstance(pattern, dict):
                    raise ValueError("pattern must be a dictionary")
                phases = pattern["phases"]
                period = pattern.get("period")
                if (isinstance(period, bool) or not isinstance(period, int)
                        or not isinstance(phases, list) or period != len(phases)):
                    raise ValueError("pattern period must equal its number of phases")
                certificate = certify_seed(seed, base, pattern)
                if certificate["status"] != "proved_by_symbolic_family":
                    rejected.append({"base": base, "seed_decimal": seed,
                                     "reason": "recertification_failed",
                                     "certificate_status": certificate["status"],
                                     "detail": certificate.get("reason")})
                    continue
            except (KeyError, TypeError, ValueError) as error:
                rejected.append({"base": base, "seed_decimal": seed,
                                 "reason": "invalid_claimed_row", "detail": str(error)})
                continue
            accepted.append((base, seed, pattern["start_step"], phases))

    # A stable representative is chosen within this report. Group labels
    # are report-local identifiers, not claims of a universal enumeration.
    accepted.sort(key=lambda item: (item[0], item[1], item[2], repr(item[3])))
    groups = []
    by_base_count = {}
    for base, seed, entry, phases in accepted:
        chosen = None
        witness = None
        for group in groups:
            if group["base"] != base or group["period"] != len(phases):
                continue
            witness = _witness(group["representative_phases"], phases)
            if witness is not None:
                chosen = group
                break
        if chosen is None:
            by_base_count[base] = by_base_count.get(base, 0) + 1
            chosen = {
                "group_id": f"base{base}-family{by_base_count[base]}",
                "base": base,
                "period": len(phases),
                "representative_seed_decimal": seed,
                "representative_entry_step": entry,
                "representative_phases": deepcopy(phases),
                "members": [],
            }
            groups.append(chosen)
            witness = _witness(phases, phases)
        chosen["members"].append({
            "seed_decimal": seed,
            "entry_step": entry,
            "witness_to_representative": witness,
        })

    for group in groups:
        group["member_count"] = len(group["members"])
        group["seed_count"] = len({member["seed_decimal"] for member in group["members"]})
    return {
        "status": "exact_affine_tail_classification",
        "equivalence": "same base and period; cycle rotation plus integer parameter shift",
        "recertified": True,
        "claimed_proved_rows": claimed,
        "classified_rows": len(accepted),
        "classified_seed_count": len({(item[0], item[1]) for item in accepted}),
        "ignored_nonproved_rows": ignored,
        "group_count": len(groups),
        "group_counts_by_base": {str(base): count for base, count in sorted(by_base_count.items())},
        "groups": groups,
        "rejected": rejected,
        "limitations": [
            "Groups identify equal eventual family tails, not equal finite seed prefixes.",
            "Different periods, parameter rescalings, and residue subfamilies are not merged.",
            "A separate group does not prove disjoint orbits or mathematical novelty.",
            "Group identifiers and representatives are local to the supplied report.",
        ],
    }
