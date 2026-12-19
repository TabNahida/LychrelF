"""Audit explicit all-base endpoint potentials and their sharp witnesses."""

import json
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.exterior_universal_bounds import (
    endpoint_potentials, scalar_endpoint_step, universal_endpoint_bounds,
)
from lychrelf.periodic_bulk import bulk_successors


def seven_step_bulk_cycle(base):
    """A universal false lead: no repeated traversal has an endpoint lift."""
    m = base-1
    states = [((0, 0, m), (0, 0, m)),
              ((1, 0, m-1), (m-1, 0, 1)),
              ((m, 0, m), (m, m, 0)),
              ((m, 0, 0), (0, m, 0)),
              ((m, m, 0), (0, m, m)),
              ((0, m, 0), (0, 0, m)),
              ((0, m, m), (m, 0, m))]
    cycle = []
    for i, source in enumerate(states):
        target = states[(i+1) % len(states)]
        overflow = int(i != 6)
        matches = [edge for edge in bulk_successors(base, source)
                   if edge[1] == target and edge[2] == overflow]
        assert len(matches) == 1
        cycle.append(matches[0])
    return cycle


def main():
    rows, scalar_edges = [], 0
    for base in range(2, 257):
        bound = universal_endpoint_bounds(base)
        for source in range(1, 2*base-1):
            before = endpoint_potentials(base, source)
            for carry in (0, 1):
                target, overflow = scalar_endpoint_step(base, source, carry)
                after = endpoint_potentials(base, target)
                for i, name in enumerate(("lower_inequality", "upper_inequality")):
                    coeff = bound[name]
                    reduced = (coeff["growth_coefficient"]*overflow
                               +coeff["period_coefficient"]+before[i]-after[i])
                    assert reduced >= 0
                scalar_edges += 1
        seven_step_bulk_cycle(base)
        rows.append(bound)
    # These very large bases exercise binary carry/length transitions without
    # presenting a finite sample as the proof for all bases.
    large = []
    for exponent in (10, 31, 63, 127):
        for base in (2**exponent-1, 2**exponent, 2**exponent+1):
            bound = universal_endpoint_bounds(base)
            sums = {1, 2, base-2, base-1, base, base+1, 2*base-3, 2*base-2}
            for power in range(base.bit_length()+1):
                sums.update((2**power-1, 2**power, 2**power+1,
                             base-1+2**power-1, base-1+2**power,
                             base-1+2**power+1))
            for source in sorted(s for s in sums if 1 <= s <= 2*base-2):
                before = endpoint_potentials(base, source)
                for carry in (0, 1):
                    target, overflow = scalar_endpoint_step(base, source, carry)
                    after = endpoint_potentials(base, target)
                    for i, name in enumerate(("lower_inequality", "upper_inequality")):
                        coeff = bound[name]
                        assert (coeff["growth_coefficient"]*overflow+coeff["period_coefficient"]
                                +before[i]-after[i]) >= 0
                    scalar_edges += 1
            seven_step_bulk_cycle(base)
            large.append(bound)
    unit_bulk_bounds = []
    for base in range(4, 65, 2):
        modulus = base-1
        order = 1
        while pow(2, order, modulus) != 1:
            order += 1
        upper = Fraction(universal_endpoint_bounds(base)["maximum_growth_rate"])
        period = order
        while upper*period < modulus:
            period += order
        unit_bulk_bounds.append({"base": base, "bulk_digit_condition": "gcd(d,base-1)=1",
                                 "bulk_period_multiple": order, "growth_multiple": modulus,
                                 "necessary_minimum_period_from_these_filters": period})
    result = {"status": "explicit_universal_endpoint_potentials_audited",
              "proof_document": "docs/universal-exterior-growth.md",
              "complete_base_range": [2, 256], "rows": rows,
              "large_base_checks": large, "scalar_edges_checked": scalar_edges,
              "unit_bulk_one_run_lower_bounds": unit_bulk_bounds,
              "unliftable_seven_step_bulk_cycle": {
                  "period": 7, "growth": 6, "base_six_example": seven_step_bulk_cycle(6),
                  "scope": "Exists in every base >=2, but no repeated traversal has an endpoint lift. Mean growth excludes b>=3; parity and odd spacing of zero labels exclude base two."},
              "limitations": ["Tight endpoint walks need not be realizable by complete digit families.",
                              "All-base conclusions rely on the written inequalities, not finite sampling."]}
    path = ROOT/"results/universal_exterior_growth.json"
    path.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({"status": result["status"], "scalar_edges_checked": scalar_edges,
                      "complete_bases": len(rows), "large_bases": len(large)}))


if __name__ == "__main__":
    main()
