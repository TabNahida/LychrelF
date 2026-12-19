"""Exact simple-cycle insertions in the frozen width-fifteen carry catalogue.

Finite failed prefixes and singleton domains give all-repetition conclusions.
Unresolved self-loops retain their explicit repetition budget. The compact
audit saves every controlled template and every distinct fixed-edge query.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import gzip
import json
from math import gcd
from pathlib import Path

from parametric_core_bases import Domain, odd_domain, starts
from probe_core_carry_pumping import (
    bitword, contains, fixed_edge, numeric_state, simple_cycles, state_record,
)

ROOT = Path(__file__).resolve().parents[1]
SOURCE = "results/parametric_core_layers_width15.json"
BUDGET = 32


class Linear(tuple):
    """Coefficients of free p, t, base b, and one."""

    def __new__(cls, values):
        return tuple.__new__(cls, map(F, values))

    def __add__(self, other):
        if isinstance(other, int):
            other = Linear((0, 0, 0, other))
        return Linear(a+b for a, b in zip(self, other))

    __radd__ = __add__

    def __mul__(self, scalar):
        return Linear(a*scalar for a in self)

    __rmul__ = __mul__

    def __neg__(self):
        return self*-1

    def __sub__(self, other):
        return self+(-other)

    def __truediv__(self, divisor):
        return self*F(1, divisor)


def coordinate_edge(p, t, old, new):
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    base = Linear((0, 0, 1, 0))
    k = -3*hnl+4*hr+2*cnl+2*cr+2*dnl+enl+er
    j = hnl+2*dnl-2*dr+enl+er
    c = 3*hl-4*hnr-2*cl-2*cnr-2*dl-el-enr
    d = -2*hl-4*dl+4*dnr-2*el-2*enr
    high = p-hl+base*hnl+hnr-base*hr
    return (-3*p-2*t+base*k+c)/4, (2*p-4*t+2*base*j+d)/4, high


def product(left, right):
    a, b = left
    c, d = right
    return [a*c, a*d+b*c, b*d]


def norm_certificate(state, suffix, parity):
    """Necessary quadratic inequality, retaining cases where it gives no bound."""
    p, t = Linear((1, 0, 0, 0)), Linear((0, 1, 0, 0))
    bits = state[2:]
    pp, tt, _ = coordinate_edge(p, t, bits, bits)
    dp, dt = Linear((0, 0, *pp[2:])), Linear((0, 0, *tt[2:]))
    fp, ft = (8*dp-2*dt)/15, (2*dp+7*dt)/15
    affine = lambda a: Linear((0, 0, F(a.a, a.denominator), F(a.c, a.denominator)))
    u0, v0 = (affine(state[0])-fp)[2:], (affine(state[1])-ft)[2:]
    q0 = [4*a-2*b+4*c for a, b, c in
          zip(product(u0, u0), product(u0, v0), product(v0, v0))]
    x, y = p, t
    for new in suffix:
        x, y, high = coordinate_edge(x, y, bits, new)
        bits = new
    _, _, _, _, el, er, hl, hr = bits
    base = Linear((0, 0, 1, 0))
    center = 4*y-x+2*el+hl-base*(2*er+hr) if parity == "odd" else x-high
    offset = (fp*center[0]+ft*center[1]+Linear((0, 0, *center[2:])))[2:]
    dual = (4*center[0]**2+2*center[0]*center[1]+4*center[1]**2)/15
    inequality = [a-dual*b for a, b in zip(product(offset, offset), q0)]
    upper = None
    if inequality[0] > 0:
        # Find an explicit integer beyond the positive root. Positivity and
        # positive derivative there prove exclusion of every larger base.
        ceiling = 2
        a, b, c = inequality
        while a*ceiling**2+b*ceiling+c <= 0 or 2*a*ceiling+b <= 0:
            ceiling += 1
        upper = ceiling-1
    divisor = (q0 == [F(1, 15), F(29, 120), F(19, 60)] and
               ((bitword([state[2:]]) == ["00001100"] and
                 bitword(suffix) == ["00001100"] and parity == "even") or
                (bitword([state[2:]]) == ["11000000"] and not suffix and parity == "odd")))
    if divisor:
        upper = 9
    return {
        "fixed_point_coefficients_b_one": [list(map(str, fp[2:])), list(map(str, ft[2:]))],
        "initial_norm_coefficients_b2_b_one": list(map(str, q0)),
        "suffix_center_coefficients_p_t_b_one": list(map(str, center)),
        "centered_offset_coefficients_b_one": list(map(str, offset)),
        "dual_norm": str(dual),
        "necessary_nonpositive_polynomial_b2_b_one": list(map(str, inequality)),
        "finite_divisor_identity_375": divisor,
        "necessary_maximum_base": upper,
    }


def new_base_recurrences(source, shortest_rows):
    """All-index necessary integer-center reductions for the two hard loops."""
    records = {}
    for base, depth, denominator, recurrence in (
            (27026, 1, 16384, [-3, 12, 64]),
            (51326, 7, 65536, [-7, -16])):
        row = source["accepting_paths"][shortest_rows[base]]
        path = [tuple(s["carries"]) for s in row["symbolic_state_path"]]
        raw = row["symbolic_state_path"][depth]
        convert = lambda a: Linear((0, 0, F(a[0], a[2]), F(a[1], a[2])))
        p, t = convert(raw["low_digit"]), convert(raw["high_image_digit"])
        terms = []
        for n in range(BUDGET+1):
            x, y, bits = p, t, path[depth]
            for nxt in path[depth+1:]:
                x, y, _ = coordinate_edge(x, y, bits, nxt)
                bits = nxt
            expression = 4*y-x+2*bits[4]+bits[6]-Linear((0, 0, 1, 0))*(2*bits[5]+bits[7])
            scale = denominator*4**n
            assert expression[0] == expression[1] == 0
            c, d = expression[2]*scale, expression[3]*scale
            assert c.denominator == d.denominator == 1
            terms.append([int(c), int(d)])
            p, t, _ = coordinate_edge(p, t, path[depth], path[depth])
        order = len(recurrence)
        for n in range(order, len(terms)):
            assert terms[n] == [sum(recurrence[k]*terms[n-1-k][j] for k in range(order)) for j in (0, 1)]
        records[str(base)] = {"source_row": shortest_rows[base], "insertion_depth": depth,
                             "center_denominator": f"{denominator} * 4**n",
                             "numerator_form": "C_n*b + D_n", "recurrence_coefficients_newest_first": recurrence,
                             "initial_pairs": terms[:order], "terms_zero_through_32": terms,
                             "integer_center_indices_zero_through_32": [n for n, (c, d) in enumerate(terms)
                                                                       if c and d % c == 0]}
    larger = records["51326"]
    c0, d0 = larger["initial_pairs"][0]
    c1, d1 = larger["initial_pairs"][1]
    wronskian = c0*d1-c1*d0
    norm = c1*c1+7*c0*c1+16*c0*c0
    assert wronskian == -2**19*5*11*101 and norm == 2**19*6137
    assert norm % 101 == 72 and pow(72, 50, 101) == 100
    for n, ((c, d), (cn, dn)) in enumerate(zip(larger["terms_zero_through_32"], larger["terms_zero_through_32"][1:])):
        assert c*dn-cn*d == wronskian*16**n
        assert cn*cn+7*c*cn+16*c*c == norm*16**n and c % 8 == 7
    larger["all_index_necessary_center_numerators"] = [-1, 55]
    larger["wronskian_at_zero"] = wronskian
    larger["quadratic_norm_at_zero"] = norm
    larger["mod101_nonresidue"] = {"residue": 72, "euler_exponent": 50, "power_residue": 100}

    smaller = records["27026"]
    conic = [38, -29, 8, 586320, -281280, 1758438400]
    for n, (c, d) in enumerate(smaller["terms_zero_through_32"]):
        e = 4**n
        assert sum(a*b for a, b in zip(conic, (c*c, c*d, d*d, c*e, d*e, e*e))) == 0
        assert c % 8 == 7
    assert conic[-1] == 2**10*5**2*149*461
    assert conic[3] % 5 == conic[4] % 5 == 0 and conic[-1] % 125 != 0
    # The normalized dual row has period 25 modulo 149. A complete closed
    # period with no zero C residue proves the exclusion for every index.
    modulus = 149
    frac = lambda a, b: a*pow(b, -1, modulus) % modulus
    row = (23216 % modulus, 53536 % modulus)
    initial, residues = row, []
    for _ in range(25):
        c = (row[0]*frac(-17, 240)+row[1]*frac(11, 120)-3264) % modulus
        residues.append({"dual_row": list(row), "normalized_C": c})
        row = ((-3*row[0]+2*row[1])*pow(4, -1, modulus) % modulus,
               (-2*row[0]-4*row[1])*pow(4, -1, modulus) % modulus)
    assert row == initial and all(r["normalized_C"] for r in residues)
    assert len({tuple(r["dual_row"]) for r in residues}) == 25
    smaller["conic_coefficient_order"] = ["C^2", "C*D", "D^2", "C*E", "D*E", "E^2"]
    smaller["conic_coefficients"] = conic
    smaller["normalized_dual_row_mod149_period"] = residues
    smaller["all_index_necessary_center_numerators"] = [-1, -2305]
    return records


def main():
    source = json.loads((ROOT/SOURCE).read_text())
    graph = defaultdict(set)
    paths = []
    for row in source["accepting_paths"]:
        path = tuple(tuple(s["carries"]) for s in row["symbolic_state_path"])
        paths.append(path)
        for old, new in zip(path, path[1:]):
            graph[old].add(new)
            graph[new]
    cycles = simple_cycles(graph)
    templates = {}
    for ri, (row, path) in enumerate(zip(source["accepting_paths"], paths)):
        for i in range(len(path)-(row["center_parity"] == "even")):
            for ci, cycle in enumerate(cycles):
                if path[i] in cycle:
                    key = path[:i+1], ci, path[i+1:], row["center_parity"]
                    templates[key] = ri, i, row["base_domain"]["minimum_base"]

    edge_records = []

    @lru_cache(None)
    def edge(state, domain, bits):
        value, failure = fixed_edge(state, domain, bits)
        row = {"source_state": state_record(state), "source_domain": domain.record(),
               "next_carries": list(bits)}
        if value is None:
            row["failure"] = failure
        else:
            target, dom, low, high, even = value
            row["output"] = {"state": state_record(target), "domain": dom.record(),
                             "low": low.record(), "high": high.record(),
                             "even_domain": even.record() if even else None}
        edge_records.append(row)
        return value

    @lru_cache(None)
    def walk(state, domain, word):
        last = None
        for bits in word:
            last = edge(state, domain, bits)
            if last is None:
                return None
            state, domain = last[:2]
        return state, domain, last[4] if last else None

    @lru_cache(None)
    def repeat_prefix(prefix, ci):
        initial = next(s for s in starts() if s[2:] == prefix[0])
        state, domain, _ = walk(initial, Domain(), prefix[1:])
        cycle = cycles[ci]
        off = cycle.index(prefix[-1])
        rotated = cycle[off:]+cycle[:off]
        loop = rotated[1:]+rotated[:1]
        states, reason = [(state, domain)], "repetition_budget"
        finite_states = set()
        for _ in range(1, BUDGET+1):
            nxt = walk(state, domain, loop)
            if nxt is None:
                reason = "failed_prefix"
                break
            state, domain = nxt[:2]
            states.append((state, domain))
            if domain.upper is not None:
                assert domain.lower == domain.upper
                numeric = numeric_state(state, domain.lower)
                if numeric in finite_states:
                    reason = "eventual_finite_state_cycle"
                    break
                finite_states.add(numeric)
        return states, reason, loop

    outcomes, unresolved, algebra, focused = [], [], {}, {}
    raw_counts, final_counts = Counter(), Counter()
    accepted_positive = []
    shortest_rows = {b: min((i for i, r in enumerate(source["accepting_paths"])
                            if r["base_domain"]["minimum_base"] == b),
                           key=lambda i: source["accepting_paths"][i]["width"])
                     for b in (27026, 51326)}
    for (prefix, ci, suffix, parity), (ri, i, base) in templates.items():
        states, reason, loop = repeat_prefix(prefix, ci)
        initial_state, initial_domain = states[0]
        accepted = []
        if (len(states) > 1 and contains(states[1][1], base) and
                numeric_state(states[1][0], base) == numeric_state(initial_state, base)):
            reason = "actual_state_loop"
        else:
            for n, (state, domain) in enumerate(states):
                ending = walk(state, domain, suffix)
                if ending is None:
                    continue
                final, final_domain, even = ending
                accepted_domain = odd_domain(final, final_domain) if parity == "odd" else even
                if accepted_domain is not None:
                    assert accepted_domain.lower == accepted_domain.upper
                    accepted.append([n, accepted_domain.lower])
                    if n:
                        accepted_positive.append([ri, i, ci, n, accepted_domain.lower])
        raw_counts[reason] += 1
        final_reason, algebra_key = reason, None
        if reason == "eventual_finite_state_cycle":
            assert accepted == [[0, base]]
            final_reason = "finite_state_cycle_excludes_positive_repetitions"
        if reason == "repetition_budget":
            assert len(loop) == 1
            key = json.dumps([state_record(initial_state), bitword(suffix), parity], sort_keys=True)
            if key not in algebra:
                algebra[key] = {"id": len(algebra), "initial_state": state_record(initial_state),
                                "initial_domain": initial_domain.record(), "suffix": bitword(suffix),
                                "parity": parity, **norm_certificate(initial_state, suffix, parity)}
            certificate = algebra[key]
            algebra_key = certificate["id"]
            bound = certificate["necessary_maximum_base"]
            if bound is not None:
                candidates = [b for b in range(2, bound+1) if contains(initial_domain, b)]
                assert candidates == [base] == [2]
                # Exact symbolic prefix domains already remove base two
                # after at most two inserted self-loops.
                first_absent = next(n for n, (_, dom) in enumerate(states) if not contains(dom, 2))
                assert first_absent <= 2 and accepted == [[0, 2]]
                certificate["only_possible_base"] = 2
                certificate["first_repetition_excluding_base_two"] = first_absent
                final_reason = "norm_proves_only_zero_repetitions"
            else:
                unresolved.append({"source_row": ri, "insertion_depth": i, "cycle_index": ci,
                                   "original_base": base, "algebra_id": algebra_key,
                                   "prefix": bitword(prefix), "loop": bitword(loop),
                                   "suffix": bitword(suffix), "parity": parity, "accepted": accepted})
        final_counts[final_reason] += 1
        cutoff = len(states) if reason == "failed_prefix" else len(states)-1
        outcomes.append([ri, i, ci, final_reason, cutoff, accepted, algebra_key])
        if ri in shortest_rows.values():
            bucket = focused.setdefault(str(base), {"source_row": ri, "cycle_insertions": 0,
                "first_traversal_failures": 0, "surviving_first_traversal": []})
            bucket["cycle_insertions"] += 1
            if cutoff == 1 and reason == "failed_prefix":
                bucket["first_traversal_failures"] += 1
            else:
                bucket["surviving_first_traversal"].append({"insertion_depth": i, "cycle_index": ci,
                    "loop": bitword(loop), "status": final_reason, "cutoff": cutoff,
                    "accepted": accepted, "algebra_id": algebra_key})

    assert not accepted_positive
    audit = {"outcome_columns": ["source_row", "insertion_depth", "cycle_index", "status",
                                 "failure_or_last_checked_repetition", "accepted_checked", "algebra_id"],
             "outcomes": outcomes, "edge_cases": edge_records}
    payload = json.dumps(audit, separators=(",", ":")).encode()+b"\n"
    audit_path = "results/width15_carry_pumping_audit.json.gz"
    (ROOT/audit_path).write_bytes(gzip.compress(payload, mtime=0))
    names = [SOURCE, "scripts/parametric_core_bases.py", "scripts/probe_core_carry_pumping.py",
             "scripts/probe_width15_carry_pumping.py", "docs/width15-carry-pumping.md", audit_path]
    report = {"status": "partial_all_repetition_classification_with_explicit_unresolved_cases",
              "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names},
              "catalogue": {"source_paths": len(paths), "vertices": bitword(sorted(graph)),
                            "edges": [bitword((u, v)) for u in sorted(graph) for v in sorted(graph[u])],
                            "simple_cycles": [bitword(cycle) for cycle in cycles]},
              "template_count": len(outcomes), "unique_prefix_cycle_pairs": repeat_prefix.cache_info().misses,
              "distinct_symbolic_edge_queries": len(edge_records), "repetition_budget": BUDGET,
              "raw_status_counts": dict(raw_counts), "proved_and_unresolved_status_counts": dict(final_counts),
              "positive_repetition_acceptances_outside_actual_state_loops": accepted_positive,
              "norm_certificates": sorted(algebra.values(), key=lambda x: x["id"]),
              "unresolved_templates": unresolved, "new_base_shortest_paths": focused,
              "new_base_recurrences": new_base_recurrences(source, shortest_rows),
              "compact_audit": audit_path,
              "scope": "One selected simple carry cycle repeated at one insertion point of one frozen accepted path. No mixed cycles, nested excursions, alternative prefixes, or unrestricted carry graph are classified."}
    (ROOT/"results/width15_carry_pumping.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: report[k] for k in ("template_count", "distinct_symbolic_edge_queries",
          "raw_status_counts", "proved_and_unresolved_status_counts")}))


if __name__ == "__main__":
    main()
