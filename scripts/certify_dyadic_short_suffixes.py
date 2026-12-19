"""Classify every suffix of at most two edges at every dyadic chain index.

Carry words are deliberately overenumerated before exact digit checks.
Norm bounds and conic divisibility give all-index certificates, not a
search over a finite range of repetition counts.
"""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, lcm
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.dyadic_chain_acceleration import max_loop_repetitions
from parametric_core_bases import Affine, Domain, starts, odd_domain
from probe_core_carry_pumping import fixed_edge
from probe_width15_carry_pumping import Linear, coordinate_edge, norm_certificate
from certify_carry_pumping_remainder import derive_conic, suffix_form
from probe_dyadic_exits import witness

LOOP = tuple(map(int, "00001100"))
INITIAL = (Affine(1, -2, 16), Affine(5, -2, 8), *LOOP)
TRANSFER = [[0, 1, 0], [0, 0, 1], [64, 12, -3]]
LIFT_B = [[21, 4, -1], [-64, 9, 7], [448, 20, -12]]
MODULI = (8, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
ORBIT_CAP = 10000


def affine_linear(value):
    return Linear((0, 0, F(value.a, value.denominator), F(value.c, value.denominator)))


def bitword(bits):
    return "".join(map(str, bits))


def cases():
    first = [(0, g, 0, f, 1, e, 0, h) for g, f, e, h in product((0, 1), repeat=4)]
    all_bits = list(product((0, 1), repeat=8))
    for path in [()] + [(s,) for s in first] + [(s, t) for s in first for t in all_bits]:
        bits = path[-1] if path else LOOP
        if bits[0] == bits[1] and bits[2] == bits[3]:
            yield path, "odd"
        if path:
            old = path[-2] if len(path) > 1 else LOOP
            if (bits[:2] == (old[1], old[0]) and bits[2:4] == (old[3], old[2])
                    and bits[4] == bits[5] and bits[6] == bits[7]):
                yield path, "even"


def center_data(path, parity):
    form = suffix_form(LOOP, list(map(bitword, path)), parity)
    p, t = map(affine_linear, INITIAL[:2])
    raw = []
    for n in range(3):
        residual = p*form[0] + t*form[1] + Linear((0, 0, *form[2:]))
        raw.append([residual[k]*4**n for k in (2, 3)])
        p, t, _ = coordinate_edge(p, t, LOOP, LOOP)
    denominator = lcm(*(v.denominator for row in raw for v in row))
    common = gcd(*(int(v*denominator) for row in raw for v in row))
    scale = F(denominator, common)
    initial = [[int(v*scale) for v in row] for row in raw]
    assert all(pair[0] % 2 for pair in initial)
    norm = norm_certificate(INITIAL, path, parity)
    norm["initial_state"] = {
        "low_digit": INITIAL[0].record(), "high_image_digit": INITIAL[1].record(),
        "carries": list(LOOP),
    }
    conic = derive_conic(norm, scale)["conic_coefficients"]
    assert conic[-1] != 0
    return {
        "suffix_center_form": list(map(str, form)), "normalization_scale": str(scale),
        "initial_pairs": initial, "conic_coefficients": conic,
        "necessary_norm_polynomial": norm["necessary_nonpositive_polynomial_b2_b_one"],
        "dual_norm": norm["dual_norm"], "cases": [],
    }


def signed_odd_divisors(value):
    value = abs(value)
    while value % 2 == 0:
        value //= 2
    return sorted({sign*factor for d in range(1, isqrt(value)+1) if value % d == 0
                   for factor in (d, value//d) for sign in (-1, 1)})


def orbit(initial, modulus):
    start = tuple(c % modulus for c in initial)
    current, states = start, []
    for _ in range(ORBIT_CAP):
        states.append(list(current))
        a, b, c = current
        current = (b, c, (64*a+12*b-3*c) % modulus)
        if current == start:
            assert len({tuple(row) for row in states}) == len(states)
            return {"modulus": modulus, "states": states, "closing_state": list(current)}
    raise ValueError("modular orbit did not close within the declared cap")


def coefficient_values(initial):
    values = {i: F(v) for i, v in enumerate(initial)}
    for i in range(3, 5):
        values[i] = -3*values[i-1]+12*values[i-2]+64*values[i-3]
    for i in range(-1, -4, -1):
        values[i] = (values[i+3]+3*values[i+2]-12*values[i+1])/64
    return values


def certify_group(row):
    a, b, c = map(F, row["necessary_norm_polynomial"])
    if a > 0:
        boundary = 2
        while a*boundary**2+b*boundary+c <= 0 or 2*a*boundary+b <= 0:
            boundary += 1
        assert boundary <= 16
        return {"method": "norm_bound", "maximum_base": boundary-1,
                "positive_polynomial_at_boundary": str(a*boundary**2+b*boundary+c),
                "positive_derivative_at_boundary": str(2*a*boundary+b)}
    initial = [pair[0] for pair in row["initial_pairs"]]
    targets = signed_odd_divisors(row["conic_coefficients"][-1])
    original_targets, rejections = targets[:], []
    for modulus in MODULI:
        current = orbit(initial, modulus)
        residues = {s[0] for s in current["states"]}
        rejected = [v for v in targets if v % modulus not in residues]
        if rejected:
            rejections.append({**current, "excluded_targets": rejected})
            targets = [v for v in targets if v not in rejected]
        if not targets:
            break
    values = coefficient_values(initial)
    mod3, lifts = orbit(initial, 3), []
    assert len(mod3["states"]) == 3
    for target in targets:
        anchors = [i for i, v in values.items() if v == target
                   and all(values[i+j].denominator == 1 for j in range(3) if i+j in values)
                   and i+2 in values]
        assert len(anchors) == 1, (initial, target, anchors)
        anchor = anchors[0]
        assert [i for i, s in enumerate(mod3["states"]) if s[0] == target % 3] == [anchor % 3]
        vector = [int(values[anchor+j]) for j in range(3)]
        derivative = sum(a*b for a, b in zip(LIFT_B[0], vector))
        assert derivative % 3
        lifts.append({"target": target, "anchor_index": anchor, "anchor_vector": vector,
                      "projected_derivative": derivative,
                      "permitted_nonnegative_indices": [anchor] if anchor >= 0 else []})
    return {"method": "odd_conic_divisors_and_lifting", "initial_targets": original_targets,
            "modular_rejections": rejections, "remaining_targets": targets,
            "mod3_orbit": mod3, "lifting_certificates": lifts}


def numeric_case(n, base, case):
    maximum = max_loop_repetitions(base)
    if maximum is None or n > maximum:
        return {"accepted": False, "reason": "outside_exact_chain_domain"}
    state, domain = starts()[2], Domain(base, 1, base, base)
    path = [LOOP]*(n+1) + [tuple(map(int, word)) for word in case["suffix"]]
    last = None
    for depth, bits in enumerate(path):
        last, failure = fixed_edge(state, domain, bits)
        if last is None:
            return {"accepted": False, "reason": "failed_digit_edge", "depth": depth,
                    "failure": failure}
        state, domain = last[:2]
    center = odd_domain(state, domain) if case["parity"] == "odd" else last[4]
    if center is None:
        return {"accepted": False, "reason": "failed_center"}
    return {"accepted": True, "integer_witness": witness(n, case["suffix"], case["parity"], base)}


def main():
    groups = {}
    for path, parity in cases():
        row = center_data(path, parity)
        key = tuple(tuple(pair) for pair in row["initial_pairs"])
        groups.setdefault(key, row)["cases"].append({"suffix": list(map(bitword, path)), "parity": parity})
    rows, candidates, accepted = list(groups.values()), [], []
    for index, row in enumerate(rows):
        proof = row["proof"] = certify_group(row)
        tests = set()
        if proof["method"] == "norm_bound":
            for base in range(2, proof["maximum_base"]+1, 16):
                maximum = max_loop_repetitions(base)
                assert maximum is not None
                for n in range(maximum+1):
                    pair = row["initial_pairs"][n]
                    if pair[0]*base+pair[1] == 0:
                        tests.add((n, base))
        else:
            for lift in proof["lifting_certificates"]:
                for n in lift["permitted_nonnegative_indices"]:
                    c, d = row["initial_pairs"][n]
                    if d % c == 0 and -d//c >= 2:
                        tests.add((n, -d//c))
        for n, base in sorted(tests):
            for case in row["cases"]:
                result = {"group": index, "repetitions": n, "base": base, **case,
                          **numeric_case(n, base, case)}
                candidates.append(result)
                if result["accepted"]:
                    accepted.append(result)
    assert len(rows) == 502 and sum(len(r["cases"]) for r in rows) == 1094
    assert [(r["repetitions"], r["base"], r["suffix"], r["parity"]) for r in accepted] == [
        (0, 2, ["00001100"], "even"),
        (0, 2, ["00011100", "00111101"], "odd"),
    ]
    sources = [
        "docs/dyadic-short-suffixes.md", "scripts/certify_dyadic_short_suffixes.py",
        "scripts/validate_dyadic_short_suffixes.py", "scripts/probe_width15_carry_pumping.py",
        "scripts/certify_carry_pumping_remainder.py", "scripts/probe_core_carry_pumping.py",
        "scripts/probe_dyadic_exits.py", "scripts/parametric_core_bases.py",
        "lychrelf/dyadic_chain_acceleration.py", "results/dyadic_chain_acceleration_validation.json",
    ]
    report = {
        "status": "all_index_two_edge_suffix_classification_certified", "maximum_suffix_edges": 2,
        "hierarchy_index_cutoff": None, "base_cutoff": None,
        "candidate_carry_words_with_parity": 1094, "center_recurrence_groups": len(rows),
        "recurrence_newest_first": [-3, 12, 64], "transfer_matrix": TRANSFER,
        "lifting_prime": 3, "lifting_exponent": 3, "lifting_B": LIFT_B,
        "groups": rows, "exact_candidate_checks": candidates, "accepted": accepted,
        "budgets": {"maximum_suffix_edges": 2, "modular_orbit_cap": ORBIT_CAP,
                    "certificate_moduli": list(MODULI)},
        "scope": "Every legal hierarchy index and every integer base, for suffixes of zero, one, or two edges. The two listed binary cores are complete. No longer-suffix classification or ordinary Lychrel family is claimed.",
        "source_sha256": {n: sha256((ROOT/n).read_bytes()).hexdigest() for n in sources},
    }
    (ROOT/"results/dyadic_short_suffixes.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "groups": len(rows),
                      "bounded_groups": sum(r["proof"]["method"] == "norm_bound" for r in rows),
                      "lifting_certificates": sum(len(r["proof"].get("lifting_certificates", [])) for r in rows),
                      "exact_candidates": len(candidates), "accepted": len(accepted)}))


if __name__ == "__main__":
    main()
