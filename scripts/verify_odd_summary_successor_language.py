"""Certify the odd-base image language and exact one-Q summary relation.

The universal exclusions are proved in the companion note.  This checker
audits their finite spatial-algebra steps and certifies an affine witness
for every permitted edge for every integer t >= 1, b = 16*t+3.  Complete
radial-profile controls use independent retained-width integer arithmetic.
No prior report is regenerated.
"""

from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.verify_inner_carry_summary_monoid import (  # noqa: E402
    ALL3, EMPTY, EVEN, ODD3, NAMES, abstract_action, label,
)

REPORT = ROOT / "results/odd_summary_successor_language.json"
NOTE = ROOT / "docs/odd-summary-successor-language.md"
J_ODD = frozenset(("000000", "000011", "011000", "011011", "100100", "111100"))
J_EVEN = J_ODD | {"001011"}
K = J_ODD - {"000011"}
RELATION = {
    0: {"000000": J_ODD, "000011": K, "001011": {"000000"},
        "011000": {"100100"}, "011011": J_ODD, "011100": {"100100"}},
    1: {"000000": J_EVEN, "000001": {"011011", "111100"}, "000011": K,
        "011000": {"100100"}, "011001": {"100100"}, "011011": J_EVEN,
        "011100": {"100100"}},
}

# Each pair (a,c) denotes the affine digit a*t+c.  Digits are least first.
# All entries have one fixed carry pattern valid throughout t >= 1.
RECIPES = (
    (0, "000000", "000000", ((0, 0), (0, 0))),
    (0, "000000", "011011", ((4, 0), (0, 0))),
    (0, "001011", "000000", ((8, 1), (0, 0))),
    (0, "011011", "000000", ((8, 2), (0, 0))),
    (0, "011011", "011011", ((12, 1), (0, 0))),
    (0, "011100", "100100", ((16, 2), (0, 0))),
    (0, "000000", "000011", ((4, 0), (0, 0), (0, 0), (0, 0))),
    (0, "000000", "011000", ((8, 0), (16, 2), (0, 1), (0, 0))),
    (0, "000000", "100100", ((8, 0), (16, 2), (2, 0), (0, 0))),
    (0, "000000", "111100", ((8, 0), (16, 2), (4, 2), (0, 0))),
    (0, "000011", "011000", ((8, 0), (16, 2), (8, 2), (0, 0))),
    (0, "000011", "100100", ((8, 0), (16, 2), (8, 3), (0, 0))),
    (0, "000011", "111100", ((8, 0), (16, 2), (12, 3), (0, 0))),
    (0, "000011", "000000", ((8, 1), (0, 0), (0, 0), (0, 0))),
    (0, "011011", "000011", ((12, 1), (0, 0), (0, 0), (0, 0))),
    (0, "011011", "011000", ((16, 1), (16, 2), (0, 1), (0, 0))),
    (0, "011011", "100100", ((16, 1), (16, 2), (2, 0), (0, 0))),
    (0, "011011", "111100", ((16, 1), (16, 2), (4, 2), (0, 0))),
    (0, "011000", "100100", ((16, 2), (0, 0), (0, 0), (0, 0))),
    (0, "000011", "011011", ((8, 0), (16, 2), (16, 2), (4, 0), (8, 2), (0, 0))),
    (1, "000000", "000000", ((0, 0),)),
    (1, "000000", "001011", ((2, 0),)),
    (1, "000000", "011011", ((2, 1),)),
    (1, "000001", "011011", ((4, 0),)),
    (1, "011011", "000000", ((4, 1),)),
    (1, "011011", "011011", ((8, -1),)),
    (1, "011100", "100100", ((8, 1),)),
    (1, "000000", "000011", ((4, 0), (0, 0), (0, 0))),
    (1, "000000", "100100", ((8, 0), (8, 2), (0, 0))),
    (1, "000000", "111100", ((8, 0), (12, 1), (0, 0))),
    (1, "000001", "111100", ((8, 0), (12, 2), (0, 0))),
    (1, "000011", "100100", ((8, 0), (12, 3), (0, 0))),
    (1, "000011", "111100", ((8, 0), (16, 1), (0, 0))),
    (1, "000011", "000000", ((8, 1), (0, 0), (0, 0))),
    (1, "011011", "000011", ((12, 1), (0, 0), (0, 0))),
    (1, "011011", "100100", ((16, 1), (8, 2), (0, 0))),
    (1, "011011", "111100", ((16, 1), (12, 1), (0, 0))),
    (1, "011000", "100100", ((16, 2), (0, 0), (0, 0))),
    (1, "011001", "100100", ((16, 2), (4, 0), (0, 0))),
    (1, "000000", "011000", ((8, 0), (16, 2), (8, 1), (0, 1), (0, 0))),
    (1, "000011", "011000", ((8, 0), (16, 2), (8, 1), (8, 2), (0, 0))),
    (1, "000011", "011011", ((8, 0), (16, 2), (10, 1), (8, 2), (0, 0))),
    (1, "011011", "001011", ((12, 1), (0, 0), (14, 2), (0, 0), (0, 0))),
    (1, "011011", "011000", ((16, 1), (16, 2), (8, 1), (0, 1), (0, 0))),
)


def affine_sum(*terms):
    return tuple(map(sum, zip(*terms)))


def affine_subtract(x, y):
    return x[0]-y[0], x[1]-y[1]


def affine_nonnegative(x):
    """Necessary and sufficient for a*t+c >= 0 at every real t >= 1."""
    return x[0] >= 0 and x[0]+x[1] >= 0


BASE = (16, 3)


def audit_affine_digit(digit, certificate):
    complement = affine_subtract((16, 2), digit)
    assert affine_nonnegative(digit), digit
    assert affine_nonnegative(complement), (digit, complement)
    certificate.add((digit, complement))


def affine_add(x, y, carry, certificate):
    assert len(x) == len(y) and carry in (0, 1)
    digits, carries = [], [carry]
    for u, v in zip(x, y):
        total = affine_sum(u, v, (0, carry))
        # The t=1 value proposes a carry.  The two universal inequalities
        # below prove it, so this is not an inference from one sample.
        carry = sum(total)//19
        assert carry in (0, 1)
        digit = affine_subtract(total, (BASE[0]*carry, BASE[1]*carry))
        audit_affine_digit(digit, certificate)
        digits.append(digit)
        carries.append(carry)
    return tuple(digits), carry, tuple(carries)


def affine_summary(word, certificate):
    summary, traces = [], []
    for alpha in (0, 1):
        v, e, first = affine_add(word, word[::-1], alpha, certificate)
        row = [e]
        second = []
        for beta in (0, 1):
            _, eta, trace = affine_add(v, v[::-1], beta, certificate)
            row.append(eta)
            second.append(trace)
        summary.extend(row)
        traces.append({"first_carries": first, "residue_digits": v,
                       "second_carries_beta0_beta1": second})
    return label(summary), traces


def affine_q(word, certificate):
    v, e, first = affine_add(word, word[::-1], 0, certificate)
    assert e == 0
    y, eta, second = affine_add(v, v[::-1], 1, certificate)
    return y+((0, eta),), {"first_carries": first, "second_carries": second}


def affine_witnesses():
    certificates, records, edges = set(), [], set()
    for parity, source, target, word in RECIPES:
        assert len(word) % 2 == parity and word
        for digit in word:
            audit_affine_digit(digit, certificates)
        actual_source, source_trace = affine_summary(word, certificates)
        output, q_trace = affine_q(word, certificates)
        actual_target, target_trace = affine_summary(output, certificates)
        assert (actual_source, actual_target) == (source, target)
        edge = (parity, source, target)
        assert edge not in edges
        edges.add(edge)
        records.append({"source_width_parity": parity, "source": source,
                        "target": target, "source_affine_digits_low_first": word,
                        "output_affine_digits_low_first": output,
                        "source_summary_carries": source_trace,
                        "q_carries": q_trace, "output_summary_carries": target_trace})
    expected = {(p, s, d) for p, rows in RELATION.items()
                for s, targets in rows.items() for d in targets}
    assert edges == expected and len(edges) == 44
    assert {d for p, _, d in edges if p == 0} == J_ODD
    assert {d for p, _, d in edges if p == 1} == J_EVEN
    return {"scope": "Carry inequalities for real t>=1; digit-word theorem for integer t>=1, b=16*t+3",
            "witness_count": len(records), "witnesses": records,
            "distinct_digit_range_inequalities": [
                {"digit": d, "base_minus_one_minus_digit": e,
                 "digit_slope_and_at_t1": [d[0], sum(d)],
                 "complement_slope_and_at_t1": [e[0], sum(e)]}
                for d, e in sorted(certificates)]}


def finite_upper_checks():
    names = ("Z", "L-", "L+", "L1", "N", "H0")
    before = {}
    for parity, states in ((0, EVEN+(EMPTY,)), (1, ODD3)):
        got = {label(abstract_action(a, s)) for a in names for s in states}
        before[str(parity)] = sorted(got)
        excluded = {"011100"} if parity == 0 else {
            "011100", "000001", "011001", "101100"}
        assert got - excluded == (J_ODD if parity else J_EVEN)
    # These complete finite checks establish that no other wrapper action
    # can produce any of the rows used in the universal exclusion proof.
    neutral_sources = {"011000", "011001", "011100"}
    origins = {target: [] for target in neutral_sources | {"000011", "000001"}}
    for name in NAMES:
        for inner in ALL3:
            target = label(abstract_action(name, inner))
            if target in origins:
                origins[target].append([name, label(inner)])
            if target in neutral_sources:
                assert name == "N" and inner[0] == 0
            if target == "000011":
                assert ((name == "L-" and inner[0] == 1 and inner[1:3] == (1, 1))
                        or (name == "L+" and inner[0] == 0 and inner[1:3] == (0, 0)))
            if target == "000001":
                assert name == "L-" and inner[0] == 1 and inner[1:3] == (0, 1)
    neutral_image = {label(abstract_action("N", s)) for s in ALL3}
    assert neutral_image & J_EVEN == neutral_image & J_ODD == K - {"000000"}
    for parity, states in ((0, EVEN), (1, ODD3)):
        assert set(RELATION[parity]) == {label(s) for s in states if s[0] == 0}
    return {"head_at_most_b_tables_before_exclusions_by_width_parity": before,
            "complete_special_wrapper_preimages": origins,
            "neutral_wrapper_image": sorted(neutral_image)}


def induced_image_graph():
    graph = {str(p): {s: sorted(RELATION[p].get(s, ())) for s in sorted(states)}
             for p, states in ((0, J_EVEN), (1, J_ODD))}
    counts = {p: sum(map(len, rows.values())) for p, rows in graph.items()}
    assert counts == {"0": 19, "1": 20}
    for p, rows in graph.items():
        assert {s for s, targets in rows.items() if not targets} == {"100100", "111100"}
        assert rows["011000"] == ["100100"]
        assert "000000" in rows["000000"]
        assert "011011" in rows["011011"]
    return {"semantics": "Necessary containing graph for post-image trajectories; edgewise image provenance unclaimed",
            "successors_by_current_width_parity": graph,
            "edge_counts_by_current_width_parity": counts, "total_edges": sum(counts.values()),
            "vertices": sum(map(len, graph.values())),
            "terminal_labels": ["100100", "111100"],
            "one_remaining_defined_map_label": "011000",
            "infinite_abstract_paths": "Alternate parity copies of 000000, or of 011011"}


def integer_digits(value, width, base):
    out = []
    for _ in range(width):
        value, digit = divmod(value, base)
        out.append(digit)
    assert value == 0
    return tuple(out)


def integer_value(word, base):
    value = 0
    for digit in reversed(word):
        value = base*value+digit
    return value


def integer_reverse(value, width, base):
    out = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        out = base*out+digit
    assert value == 0
    return out


def integer_summary(word, base):
    width, value = len(word), integer_value(word, base)
    B, rev = base**width, integer_value(word[::-1], base)
    out = []
    for alpha in (0, 1):
        e, v = divmod(value+rev+alpha, B)
        s = v+integer_reverse(v, width, base)
        out.extend((e, s//B, (s+1)//B))
    return label(out)


def integer_q(word, base):
    width, B = len(word), base**len(word)
    v = integer_value(word, base)+integer_value(word[::-1], base)
    if v >= B:
        return None
    return integer_digits(v+integer_reverse(v, width, base)+1, width+1, base)


def radial_words(base, width):
    for radial in product(range(2*base-1), repeat=width//2):
        for middle in (range(base) if width % 2 else (None,)):
            word = () if middle is None else (middle,)
            for A in reversed(radial):
                low = min(A, base-1)
                word = (low,)+word+(A-low,)
            yield word


def independent_integer_controls():
    counts, edges19 = [], set()
    for base, max_width in ((19, 6), (35, 4), (51, 3)):
        profiles = defined = 0
        for width in range(1, max_width+1):
            B = base**width
            for word in radial_words(base, width):
                profiles += 1
                # Every symmetrized-plus-one image, even without Q-domain
                # provenance, must belong to the six/seven-state language.
                i = integer_value(word, base)+integer_value(word[::-1], base)+1
                image = integer_digits(i, width+1, base)
                expected = J_ODD if (width+1) % 2 else J_EVEN
                assert integer_summary(image, base) in expected
                assert i % 2 == 1 and image[0]+image[-1] <= base
                if width % 2 == 0:
                    assert i % (base+1) == 1
                source = integer_summary(word, base)
                output = integer_q(word, base)
                assert (output is None) == (source[0] == "1")
                if output is None:
                    continue
                defined += 1
                target = integer_summary(output, base)
                assert target in RELATION[width % 2][source], (base, word, source, target)
                if source == "001011":
                    assert integer_value(output, base) == B
                if source == "011100":
                    assert integer_value(output, base) == 2*B-1
                if source == "000001":
                    assert integer_value(output, base) == B-1-base**(width-1)
                    assert target == ("011011" if width == 1 else "111100")
                if base == 19:
                    edges19.add((width % 2, source, target))
        counts.append({"base": base, "max_source_width": max_width,
                       "complete_radial_profiles": profiles, "defined_q_profiles": defined})
    expected_edges = {(p, s, d) for p, rows in RELATION.items()
                      for s, targets in rows.items() for d in targets}
    assert edges19 == expected_edges
    witness_checks = 0
    parameters = (1, 2, 3, 9, 32, 14043, 10**18)
    for t in parameters:
        base = 16*t+3
        for parity, source, target, recipe in RECIPES:
            word = tuple(a*t+c for a, c in recipe)
            output = integer_q(word, base)
            assert output is not None
            assert integer_summary(word, base) == source
            assert integer_summary(output, base) == target
            witness_checks += 1
    return {"complete_profile_controls": counts,
            "complete_profile_total": sum(c["complete_radial_profiles"] for c in counts),
            "independent_affine_witness_parameters": parameters,
            "independent_affine_witness_checks": witness_checks,
            "all_44_edges_observed_at_base_19": True}


def main():
    report = {"statement_scope": "b=16*t+3, integer t>=1; all positive retained source widths",
              "image_tables_by_width_parity": {"0": sorted(J_EVEN), "1": sorted(J_ODD)},
              "exact_successor_relation_by_source_width_parity": {
                  str(p): {s: sorted(ts) for s, ts in sorted(rows.items())}
                  for p, rows in RELATION.items()},
              "edge_counts_by_source_width_parity": {
                  str(p): sum(map(len, rows.values())) for p, rows in RELATION.items()},
              "induced_post_image_graph": induced_image_graph(),
              "finite_upper_checks": finite_upper_checks(),
              "unbounded_affine_attainment_certificate": affine_witnesses(),
              "independent_integer_controls": independent_integer_controls(),
              "limits": ["Relation is exact over arbitrary retained source words, not over histories.",
                         "Restricting source labels to the image language is a necessary orbit graph only.",
                         "No finite-order temporal closure, universal extinction, or Lychrel claim."]}
    paths = (Path(__file__), NOTE, ROOT / "scripts/verify_inner_carry_summary_monoid.py",
             ROOT / "docs/inner-carry-summary-monoid.md")
    report["source_sha256"] = {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                               for p in paths}
    REPORT.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"report": str(REPORT.relative_to(ROOT)),
                      "exact_edges": report["edge_counts_by_source_width_parity"],
                      "affine_witnesses": len(RECIPES),
                      "integer_profiles": report["independent_integer_controls"]["complete_profile_total"]},
                     sort_keys=True))


if __name__ == "__main__":
    main()
