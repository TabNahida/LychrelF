#!/usr/bin/env python3
"""Check arithmetic and unbounded affine obligations for a valuation-three family."""

from hashlib import sha256
import json
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASELINE = "results/complete_pulse_checkpoint_verification.json"
BASELINE_SHA256 = "25aca0abeb31ec09960bd6fbce0030bcc8f7b2dc361d99b606bebe0c3c4adba5"
DOCUMENT = "docs/odd-higher-valuation-arithmetic-pulse-obstructions.md"
REPORT = "results/odd_higher_valuation_arithmetic_pulse_obstructions.json"
LOCAL = [(7, 6, 4, 2), (17, 8, 2, 15), (59, 29, 15, 4)]


def group(base, modulus, order):
    value, result = 1, {}
    for exponent in range(order):
        assert value not in result
        result[value] = exponent
        value = value * base % modulus
    assert value == 1
    return result


def preserved_inventory():
    content = (ROOT / BASELINE).read_bytes()
    assert sha256(content).hexdigest() == BASELINE_SHA256
    manifest = json.loads(content)
    bound = {}
    for key in ("inherited_non_overview_files_sha256", "new_files_sha256"):
        for path, expected in manifest[key].items():
            assert path not in ("README.md", "docs/experiments.md")
            assert path not in bound or bound[path] == expected
            assert sha256((ROOT / path).read_bytes()).hexdigest() == expected, path
            bound[path] = expected
    assert len(bound) == 2229
    return dict(baseline=BASELINE, sha256=BASELINE_SHA256,
                distinct_non_overview_paths_verified=len(bound))


def local_family_arithmetic():
    rows = []
    for p, order, logarithm, coefficient in LOCAL:
        assert all(p % q for q in range(2, int(p ** 0.5) + 1))
        H = group(-2, p, order)
        assert H[3 * pow(5, -1, p) % p] == logarithm
        lifted = pow(-2, order, p * p)
        assert lifted == 1 + coefficient * p and coefficient % p
        rows.append(dict(prime=p, order=order, ratio_logarithm=logarithm,
                         power_mod_prime_squared=lifted,
                         nonzero_lifting_coefficient=coefficient))
    assert gcd(6, 8) == 2 and gcd(6, 29) == gcd(8, 29) == 1
    assert pow(5, 8, 17) == 16 and pow(-2, 4, 17) == 16
    assert 5 not in group(-2, 17, 8) and -5 % 17 not in group(-2, 17, 8)
    assert 58 not in group(-2, 59, 29)
    # Exhaust exactly the exponent residues on which N modulo 32 depends.
    dyadic = []
    for a in range(1, 5):
        for d in range(1, 3):
            for c in range(1, 9):
                residue = pow(7, a, 32) * pow(17, d, 32) * pow(59, c, 32) % 32
                condition = a % 2 == 1 and (c - 7 + 2*a + 4*d) % 8 == 0
                assert (residue == 13) == condition
                if condition:
                    assert (a + c) % 2 == 0
                    dyadic.append([a, d % 2, c])
    assert dyadic == [[1, 1, 1], [1, 0, 5], [3, 1, 5], [3, 0, 1]]
    assert group(7021, 32, 8)[13] == 1
    H = group(-2, 7021, 696)
    e = H[3 * pow(5, -1, 7021) % 7021]
    assert e == 682 and e - 1 == 681
    return dict(local_data=rows, valuation_three_classes=dyadic,
                exponent_residue_cases_checked=64,
                odd_base_restriction="a+c even",
                exact_period="696*7^(a-1)*17^(d-1)*59^(c-1)",
                smallest_member=dict(N=7021, base=3507, ratio_logarithm=e,
                                     critical_A_phase=e-1, critical_to_root_return=15),
                all_exponent_lifting_proof_location=DOCUMENT,
                temporal_witness_lifting_asserted=False)


# Affine functions of the unbounded integer u are represented by (slope, constant).
def add(*values):
    return tuple(map(sum, zip(*values)))


def scale(factor, value):
    return tuple(factor * x for x in value)


def sub(left, right):
    return add(left, scale(-1, right))


def constant(value):
    return (0, value)


def nonnegative(value):
    assert value[0] >= 0 and 2*value[0] + value[1] >= 0


def uniform_raw_counterexample():
    m, base, top = (16, 1), (32, 3), (32, 2)
    states = [(0, 0, 0, 0, (19, 1)), (0, 0, 0, 0, (18, 2)),
              (0, 1, 0, 1, (4, 0)), (0, 1, 0, 1, (0, 0)),
              (1, 0, 1, 0, (24, 3))]
    inputs, outputs = [(9, 1), (2, -1), (32, 2), (60, 6)], [
        (37, 3), (22, 1), (36, 2), (24, 3)]
    references = [(11, 1), (10, 0), (12, 2), (8, -2)]
    normalized = [(19, 1), (18, 2), (4, -1), (0, -1), (24, 4)]
    assert scale(2, normalized[0]) == add(scale(2, references[0]), constant(-1), m)
    assert -1 % 4 == 3
    for r, rr in zip(references, references[1:]):
        assert rr == sub(scale(2, m), scale(2, r))
    for r in references:
        nonnegative(sub(r, constant(1)))
        nonnegative(sub(sub(m, constant(1)), r))
    # All margins are exact affine functions nonnegative on u>=2.
    margins = [sub(m, constant(33)),
               sub(scale(16, references[0]), sub(scale(11, m), constant(9))),
               sub(sub(scale(23, m), constant(13)), scale(32, references[0]))]
    for margin in margins:
        nonnegative(margin)
    edge_rows, margin_count = [], 0
    for j, (x, y) in enumerate(zip(inputs, outputs)):
        a, d, e, f, pending = states[j]
        A, D, E, F, following = states[j+1]
        low_first = add(x, constant(a), scale(-A, base))
        high_first = add(x, constant(D), scale(-d, base))
        low_second = add(low_first, high_first, constant(e), scale(-E, base))
        pending_second = add(low_first, high_first, constant(F), scale(-f, base))
        assert pending_second == following
        assert add(low_second, pending) == y
        assert add(pending, constant(e-f)) == normalized[j]
        for digit in (low_first, high_first, low_second, pending, following):
            nonnegative(digit)
            nonnegative(sub(top, digit))
            margin_count += 2
        nonnegative(x)
        nonnegative(sub(scale(2, top), x))
        margin_count += 2
        # Select outputs from the alternating inner pulse row formulas.
        C = sub(add(scale(3, m), constant(1)), references[j]) if j % 2 == 0 else \
            sub(sub(m, constant(1)), references[j])
        assert y == add(C, scale(j % 2, m))
        edge_rows.append(dict(source=states[j], input=x, output=y, target=states[j+1],
                              first_digits=[low_first, high_first],
                              second_low=low_second))
    assert add(states[-1][4], constant(states[-1][2]-states[-1][3])) == normalized[-1]
    N = add(scale(4, m), constant(9))
    w = add(references[0], scale(2, m), constant(6))
    assert scale(64, w) == add(scale(43, N), constant(17))
    return dict(parameter_domain="all integers u>=2, m=16u+1", reference_values=references,
                memory=-1, memory_budget=1, normalized_values=normalized,
                raw_edges=edge_rows, raw_digit_affine_margins=margin_count,
                extension_strip_affine_margins=margins,
                reference_orbit_reachability_asserted=False,
                actual_root_obstruction="64*w=17 modulo N, nonunit at the factor 17")


def bounded_memory_filter():
    local = [(7, 3), (17, 4), (59, 29)]
    groups = {p: group(4, p, order) for p, order in local}
    rows = []
    for memory in range(-73, 80, 8):
        assert memory % 8 == 7 and abs(memory) < 81
        numerator = 13 - 4*memory
        residues = {p: -numerator * pow(48, -1, p) % p for p, _ in local}
        obstructions = [{"prime": p, "residue": residues[p]} for p, _ in local
                        if residues[p] not in groups[p]]
        assert obstructions
        rows.append(dict(memory=memory, numerator=numerator, obstructions=obstructions))
    assert len(rows) == 20
    first_admitted = []
    for p, order in local:
        residue = -337 * pow(48, -1, p) % p
        first_admitted.append(dict(prime=p, order_of_four=order,
                                   residue=residue, logarithm=groups[p][residue]))
        assert pow(4, order, p*p) != 1
    assert [row["logarithm"] for row in first_admitted] == [0, 2, 22]
    assert gcd(3, 4) == gcd(3, 29) == gcd(4, 29) == 1
    K = group(4, 7021, 348)
    phase_half = K[-337 * pow(48, -1, 7021) % 7021]
    assert phase_half == 138 and 2*phase_half > 15
    # The exceptional equality requires this stronger memory congruence.
    for m_residue in (1, 9):
        for first_low in (0, 1):
            memory_residue = (11*m_residue + 4 - 8*first_low) % 16
            assert memory_residue % 8 == 7
    return dict(memory_exclusion="|s|<81 and s=7 modulo eight",
                excluded_memories=rows, local_even_phase_subgroups={
                    str(p): sorted(groups[p]) for p, _ in local},
                theorem_scope="A/C extension strip only, even phase after critical A",
                required_size_margin="m>=9*S+24, 1<=S<=80",
                admitted_boundary_memory=-81, admitted_boundary_numerator=337,
                admitted_boundary_local_logs=first_admitted,
                admitted_boundary_lifts_to_all_family_members=True,
                smallest_member_relative_phase=2*phase_half,
                critical_seed_reachability_asserted=False,
                P1_extinction_asserted=False)


def main():
    preservation = preserved_inventory()
    sources = [BASELINE, DOCUMENT, "scripts/validate_odd_higher_valuation_arithmetic_pulse_obstructions.py",
               "docs/auxiliary-stationary-rays.md", "docs/odd-prime-power-families.md",
               "docs/odd-pulse-short-memory-fatal-words.md", "docs/odd-pulse-lifted-memory.md"]
    result = dict(schema="odd-higher-valuation-arithmetic-pulse-obstructions-v1",
                  status="all_exact_obligations_passed", preservation=preservation,
                  arithmetic=local_family_arithmetic(),
                  uniform_local_counterexample=uniform_raw_counterexample(),
                  bounded_memory_filter=bounded_memory_filter(),
                  broad_scan_performed=False, inherited_producer_replayed=False,
                  finite_sampling_used_as_unbounded_proof=False,
                  proof_assistant_formalization_asserted=False,
                  source_bindings={path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources})
    (ROOT/REPORT).write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps(dict(status=result["status"], report=REPORT,
                          preserved_paths=preservation["distinct_non_overview_paths_verified"],
                          affine_raw_digit_margins=result["uniform_local_counterexample"]["raw_digit_affine_margins"],
                          excluded_small_memories=20), sort_keys=True))


if __name__ == "__main__":
    main()
