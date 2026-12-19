"""Fraction-based independent checks of carry splices and failed excursions.

No symbolic affine/domain implementation is imported. The edit-ball
enumeration uses the earlier validated transition engine; this checker
replays its accepted words and distances, not its whole search frontier.
"""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import gcd, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def add(*terms):
    return tuple(sum(t[i] for t in terms) for i in (0, 1))


def scale(s, x):
    return tuple(s*v for v in x)


def affine(raw):
    a, c, denominator = raw
    return F(a, denominator), F(c, denominator)


def record(x):
    den = lcm(x[0].denominator, x[1].denominator)
    return [int(x[0]*den), int(x[1]*den), den]


def restrict(domain, expressions, equality=None):
    if domain is None:
        return None
    residue, modulus, lower, upper = domain
    for x in expressions:
        a, c, den = record(x)
        coefficient, constant = a*modulus, a*residue+c
        common = gcd(coefficient, den)
        if constant % common:
            return None
        period = den//common
        shift = 0 if period == 1 else (-constant//common)*pow(coefficient//common, -1, period) % period
        residue, modulus = (residue+modulus*shift) % (modulus*period), modulus*period
    nonnegative = [e for x in expressions for e in (x, (1-x[0], -1-x[1]))]
    if equality is not None:
        nonnegative.extend((equality, scale(-1, equality)))
    for a, c in nonnegative:
        if a == 0:
            if c < 0:
                return None
        elif a > 0:
            bound = -c/a
            lower = max(lower, -((-bound.numerator)//bound.denominator))
        else:
            bound = -c/a
            integer = bound.numerator//bound.denominator
            upper = integer if upper is None else min(upper, integer)
    lower += (residue-lower) % modulus
    if upper is not None:
        upper -= (upper-residue) % modulus
        if lower > upper:
            return None
        if lower == upper:
            return 0, 1, lower, upper
    return residue, modulus, lower, upper


def saved_domain(raw):
    return raw["residue"], raw["modulus"], raw["minimum_base"], raw["maximum_base"]


def edge(p, t, old, new):
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    sy = add(p, (F(hnl), F(-hl)))
    high = add(sy, (F(-hr), F(hnr)))
    low = scale(F(1, 4), add(sy, scale(-4, high), scale(-2, t),
                (F(2*(cnl+cr+dnl)+enl+er), F(-2*(cl+cnr+dl)-el-enr))))
    zl = add(low, high, (F(-cnl), F(cl)))
    zr = add(low, high, (F(-cr), F(cnr)))
    fl = add(zl, zr, (F(-dnl), F(dl)))
    fr = add(zl, zr, (F(-dr), F(dnr)))
    yl = add(fl, t, (F(-enl), F(el)))
    yr = add(fl, t, (F(-er), F(enr)))
    assert add(yl, yr, (F(-hnl), F(hl))) == p
    assert add(yl, yr, (F(-hr), F(hnr))) == high
    return {"low_core_digit": low, "high_core_digit": high, "z_low": zl,
            "z_high": zr, "f_low": fl, "f_high": fr, "y_low": yl, "y_high": yr}


def integer_return(base, word):
    original = value = 0
    for d in word:
        assert 0 <= d < base
        value = value*base+d
    original = value
    reverse = lambda n, width: sum((n//base**i % base)*base**(width-1-i) for i in range(width))
    for width in (len(word), len(word)+1):
        z = value+base*reverse(value, width)+base-1-base**width
        assert 0 <= z < base**(width+1)
        value = z+reverse(z, width+1)+1
        assert 0 <= value < base**(width+1)
    assert value == (base-1)*base**(len(word)+1)+base*original


def audit_trace(data):
    path = [tuple(map(int, bits)) for bits in data["path"]]
    initial = {
        "01100110": ((F(0), F(0)), (F(1), F(-1))),
        "11100110": ((F(1, 2), F(0)), (F(1), F(-1))),
        "10001110": ((F(1, 4), F(1, 2)), (F(1, 2), F(-1))),
        "10011110": ((F(1, 4), F(1, 2)), (F(1, 2), F(0)))}
    p, t = initial[data["path"][0]]
    domain, low, high = (2, 4, 2, None), [p], []
    edges = 0
    for i, item in enumerate(data["states"]):
        state = item["state"]
        assert (affine(state["low_digit"]), affine(state["high_image_digit"]), tuple(state["carries"])) == (p, t, path[i])
        assert saved_domain(item["domain"]) == domain
        if i+1 < len(data["states"]):
            digits = edge(p, t, path[i], path[i+1])
            domain = restrict(domain, list(digits.values()))
            assert domain is not None
            p, t = digits["low_core_digit"], digits["f_high"]
            low.append(p)
            high.append(digits["high_core_digit"])
            edges += 1
    if "failure" in data:
        failed = data["failure"]
        i = len(data["states"])-1
        digits = edge(p, t, path[i], path[i+1])
        assert tuple(failed["next_carries"]) == path[i+1]
        assert affine(failed["affine_expression"]) == digits[failed["failed_expression"]]
        assert restrict(domain, list(digits.values())) is None
        return edges+1, 1, 0
    bits = path[-1]
    center = add(scale(4, t), scale(-1, p), (F(-2*bits[5]-bits[7]), F(2*bits[4]+bits[6])))
    assert affine(data["center_equation"]) == center
    assert [record(x) for x in high+low[::-1]] == data["word_affines"]
    middle = add(scale(2, t), (F(-bits[5]), F(bits[4])))
    accepted = restrict(domain, [middle], center) if bits[0] == bits[1] and bits[2] == bits[3] else None
    assert accepted == (saved_domain(data["odd_accepted_domain"]) if data["odd_accepted_domain"] else None)
    if accepted:
        witness, base = data["integer_witness"], accepted[2]
        assert accepted[2] == accepted[3] == witness["base"]
        word = [x[0]*base+x[1] for x in high+low[::-1]]
        assert all(x.denominator == 1 for x in word)
        assert list(map(int, word)) == witness["digits_most_first"]
        integer_return(base, witness["digits_most_first"])
    return edges, 0, int(bool(accepted))


def main():
    path = ROOT/"results/base2906_carry_structure.json"
    data = json.loads(path.read_text())
    for name, digest in data["source_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest
    traces = []

    def collect(value):
        if isinstance(value, dict):
            if "path" in value and "states" in value:
                traces.append(value)
            else:
                for nested in value.values():
                    collect(nested)
        elif isinstance(value, list):
            for nested in value:
                collect(nested)

    collect(data)
    totals = [0, 0, 0]
    for trace in traces:
        totals = [a+b for a, b in zip(totals, audit_trace(trace))]
    catalogue = data["catalogue"]
    vertices = catalogue["vertices"]
    edges = set(map(tuple, catalogue["edges"]))
    assert len(vertices) == len(set(vertices)) == 57 and len(edges) == 78
    source = json.loads((ROOT/"results/parametric_core_bases_width11.json").read_text())
    expected = set()
    for row in source["accepting_paths"]:
        bits = ["".join(map(str, s["carries"])) for s in row["symbolic_state_path"]]
        expected.update(zip(bits, bits[1:]))
    for trace in data["symbolic_traces"].values():
        expected.update(zip(trace["path"], trace["path"][1:]))
    assert edges == expected
    reach = {v: {t for s, t in edges if s == v} for v in vertices}
    for middle in vertices:
        for v in vertices:
            if middle in reach[v]:
                reach[v] |= reach[middle]
    components = {frozenset(t for t in vertices if t in reach[s] and s in reach[t])
                  for s in vertices if s in reach[s]}
    cycles = catalogue["simple_cycles"]
    assert len(components) == len(cycles) == 7
    assert components == {frozenset(c) for c in cycles}
    for cycle in cycles:
        internal = {(s, t) for s, t in edges if s in cycle and t in cycle}
        assert internal == set(zip(cycle, cycle[1:]+cycle[:1]))
    original = data["symbolic_traces"]["2906"]["path"]
    expected_insertions = {(i, tuple(c[c.index(v)+1:]+c[:c.index(v)+1]))
                           for i, v in enumerate(original) for c in cycles if v in c}
    assert expected_insertions == {(r["insertion_depth"], tuple(r["loop"])) for r in data["base2906_closed_excursions"]}
    assert len(expected_insertions) == 2
    for accepted in data["carry_edit_ball"]["accepted"]:
        assert sum(a != b for a, b in zip(original[1:], accepted["path"][1:])) == accepted["changed_positions"]
    observed = [(r["integer_witness"]["base"], r["changed_positions"]) for r in data["carry_edit_ball"]["accepted"]]
    assert observed == [(26, 5), (2906, 0)]
    word26 = data["carry_edit_ball"]["accepted"][0]["integer_witness"]["digits_most_first"]
    w = [6, 14, 7]
    assert word26 == w+[0]*3+[25-d for d in w]+[25]*3+w
    names = ["docs/base2906-carry-structure.md", "scripts/certify_base2906_carry_structure.py",
             "scripts/validate_base2906_carry_structure.py", "results/base2906_carry_structure.json",
             "scripts/parametric_core_bases.py", "scripts/probe_core_carry_pumping.py"]
    report = {"status": "passed", "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names},
              "trace_records_checked": len(traces), "symbolic_edges_checked": totals[0],
              "empty_prefix_domain_proofs": totals[1], "integer_return_witnesses": totals[2],
              "carry_catalogue": {"vertices": len(vertices), "edges": len(edges), "cyclic_components": len(components)},
              "base2906_possible_excursion_sites": len(expected_insertions),
              "edit_ball_check_scope": "Accepted traces, edit distances, and the base-26 run identity replayed; the full edit frontier is generated by the previously validated symbolic transition engine and is not independently re-enumerated here."}
    (ROOT/"results/base2906_carry_structure_validation.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
