"""Independent integer and symbolic-flank audit of uniform plateau buffers.

No owner production or validation routine is imported. The review derives
literal intermediate templates and proves two rational polynomial
identities in Q=b**E for each small-chain map and its final continuation.
It also scans one complete arithmetic matching period independently.
"""

from fractions import Fraction as F
import gzip
from hashlib import sha256
import json
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def value(digits, base):
    result = 0
    for d in reversed(digits):
        assert type(d) is int and 0 <= d < base
        result = base*result+d
    return result


def digits(number, base, width):
    result = []
    for _ in range(width):
        number, digit = divmod(number, base)
        result.append(digit)
    assert number == 0
    return result


def reverse(number, base, width):
    output = 0
    for _ in range(width):
        number, digit = divmod(number, base)
        output = base*output+digit
    assert number == 0
    return output


def raw(word, base):
    n, w = len(word), value(word, base)
    z = w+base*reverse(w, base, n)+base-1-base**n
    assert 0 <= z < base**(n+1)
    following = z+reverse(z, base, n+1)+1
    assert 0 <= following < base**(n+1)
    return digits(following, base, n+1), digits(z, base, n+1)


def coefficients(low, center, length, high, base):
    """Value of low + center**(length+E) + high as C0+C1*Q."""
    a = len(low)
    return (F(value(low, base))-F(center*base**a, base-1),
            F(center*base**(a+length), base-1)+value(high, base)*base**(a+length))


def encoded(poly):
    return [[str(c.numerator), str(c.denominator)] for c in poly]


def certify_symbolic_step(record, next_word, base):
    low, high, x, length = (record[k] for k in ("low_flank", "high_flank", "center_digit", "center_length"))
    p = len(low)
    assert len(high) == p and length >= 4
    v_digits = low+[x]*length+high
    m, v = len(v_digits), value(v_digits, base)
    h_value = v+reverse(v, base, m)+1
    assert h_value < base**m
    h_digits = digits(h_value, base, m)
    c = int(2*x >= base)
    h = 2*x-(base-1)*c
    d = int(2*h >= base)
    target_center = 2*h-(base-1)*d
    assert h_digits[p+1:p+length] == [h]*(length-1)
    source_low, source_high = [1]+low, high
    z_low, z_high = [0]+h_digits[:p+1], h_digits[p+length:]+[0]
    target_low, target_high = next_word[:p+3], next_word[-p-2:]
    assert next_word[p+3:-p-2] == [target_center]*(length-3)
    assert target_low[0] == 1
    w = coefficients(source_low, x, length, source_high, base)
    rw = coefficients(source_high[::-1], x, length, source_low[::-1], base)
    z = coefficients(z_low, h, length-1, z_high, base)
    rz = coefficients(z_high[::-1], h, length-1, z_low[::-1], base)
    out = coefficients(target_low, target_center, length-3, target_high, base)
    n = len(source_low)+length+len(source_high)
    expected_z = w[0]+base*rw[0]+base-1, w[1]+base*rw[1]-base**n
    expected_out = z[0]+rz[0]+1, z[1]+rz[1]
    assert z == expected_z and out == expected_out
    return {"phase": record["phase"], "source_width_without_extra": n,
            "first_terminal_carry": 0, "second_terminal_carry": target_high[-1],
            "stable_first_carry": c, "stable_second_carry": d,
            "intermediate_low_flank": z_low, "intermediate_high_flank": z_high,
            "intermediate_center_digit": h, "intermediate_center_length": length-1,
            "output_low_flank": target_low[1:], "output_high_flank": target_high,
            "output_center_digit": target_center, "output_center_length": length-3,
            "polynomials_in_Q": {"W": encoded(w), "reverse_W": encoded(rw), "Z": encoded(z),
                                  "reverse_Z": encoded(rz), "F_W": encoded(out)},
            "coefficient_identities_checked": 4,
            "scope": "Exact for every integer E>=0; Q=base**E; literal templates also certify width and digit ranges."}


def q(width, modulus):
    result = 0
    for _ in range(width-2):
        result = (4*result+2) % modulus
    return result


def parity_residue(low, center, length, high, modulus):
    alternating = lambda word: sum((-1)**i*d for i, d in enumerate(word))
    return (alternating(low)+(-1)**len(low)*center*(length % 2)
            +(-1)**(len(low)+length)*alternating(high)) % modulus


def main():
    report_path = ROOT/"results/uniform_plateau_buffers.json"
    report = json.loads(report_path.read_text())
    for relative, digest in report["source_and_artifact_sha256"].items():
        assert sha256((ROOT/relative).read_bytes()).hexdigest() == digest
    base, small, expanded = report["base"], report["small_witness"]["chain_least_first"], report["first_residue_matched_witness"]["chain_least_first"]
    assert base == 1634 and len(small) == len(expanded) == 12
    records = report["protected_center_records"]
    assert small[0] == [1, 0, 0, 852]+[22]*37+[1633, 476, 892]
    integer_maps = 0
    for chain in (small, expanded):
        for before, after in zip(chain, chain[1:]):
            following, _ = raw(before, base)
            assert following == after
            integer_maps += 1
    symbolic = []
    for phase, row in enumerate(records):
        p, length = 3+2*phase, 37-3*phase
        assert row["phase"] == phase and row["flank_width"] == p and row["center_length"] == length
        assert small[phase] == [1]+row["low_flank"]+[row["center_digit"]]*length+row["high_flank"]
        assert expanded[phase] == [1]+row["low_flank"]+[row["center_digit"]]*(length+1574)+row["high_flank"]
        following, _ = raw(small[phase], base)
        if phase < 11:
            assert following == small[phase+1]
        else:
            integer_maps += 1
        symbolic.append(certify_symbolic_step(row, following, base))
    final = expanded[-1]
    following, _ = raw(final, base)
    integer_maps += 1
    assert (final[1], final[-1], following[1], following[-1]) == (1630, 1, 1630, 1)
    radial = [final[1+i]+final[-1-i] for i in range(4)]
    assert radial == [1631, 1633, 1633, 2146]
    # All positive and negative controls below use new target flanks or
    # the saved chain; the owner's 16,232-map sweep is not repeated.
    terminal_controls = []
    for center in (0, base-1):
        for a, b in ((0, 0), (base-1, base-1)):
            observed = []
            for length in (4, 5, 8):
                word = [1, a]+[center]*length+[b]
                next_word, _ = raw(word, base)
                observed.append(next_word[0] == 1)
                integer_maps += 1
            assert len(set(observed)) == 1
            terminal_controls.append({"center": center, "flanks": [a, b], "continues": observed[0]})
    modulus, period, full_period = 1633, 385, 628705
    assert pow(4, period, modulus) == 1 and all(pow(4, period//prime, modulus) != 1 for prime in (5, 7, 11))
    assert gcd(period*390, modulus) == 1 and full_period == period*modulus
    seed, actual, matches = q(55, modulus), 550, []
    for extra in range(full_period):
        if seed == actual:
            matches.append(extra)
        seed, actual = (4*seed+2) % modulus, (actual+390) % modulus
    assert matches == [r["extra_digits"] for r in report["residue_alignment"]["classes"]]
    assert len(matches) == 385 and matches[0] == 1574
    assert seed == q(55, modulus) and actual == 550
    last = records[-1]
    family_residues = []
    for j in range(6):
        extra, width = 1574+full_period*j, 1629+full_period*j
        expected = 2*(pow(4, width-2, 3*modulus)-1)//3 % modulus
        observed = (sum(last["low_flank"])+sum(last["high_flank"])+390*(4+extra)) % modulus
        parity = parity_residue(last["low_flank"], 390, 4+extra, last["high_flank"], 1635)
        assert observed == expected and parity == (0 if (width-1) % 2 else 2)
        family_residues.append({"j": j, "width": width, "mod_1633": observed, "mod_1635": parity})
    orbit = json.loads(gzip.decompress((ROOT/"results/reachable_plateau_carries.json.gz").read_bytes()))
    row = next(r for r in orbit["rows"] if r["summary"]["base"] == 1634)["records"][1626]
    assert row == report["saved_seed_comparison"] and (row["a"], row["e"]) == (953, 0)
    assert row["width"]+1 == len(final) == 1629
    names = ["docs/uniform-plateau-buffers.md", "lychrelf/uniform_plateau_buffers.py",
             "scripts/probe_uniform_plateau_buffers.py", "scripts/validate_uniform_plateau_buffers.py",
             "lychrelf/raw_plateau_history.py", "results/uniform_plateau_buffers.json",
             "results/uniform_plateau_buffers_validation.json", "results/reachable_plateau_carries.json.gz",
             "docs/uniform-plateau-buffers-review.md", "scripts/review_uniform_plateau_buffers.py"]
    result = {"status": "passed_no_conceptual_defect_found",
              "source_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in names},
              "review_script": "scripts/review_uniform_plateau_buffers.py",
              "integer_raw_maps_checked": integer_maps,
              "symbolic_flank_identities": symbolic,
              "rational_coefficient_equalities": sum(r["coefficient_identities_checked"] for r in symbolic),
              "terminal_controls": terminal_controls,
              "complete_arithmetic_period": {"length": full_period, "solutions": len(matches), "minimum": matches[0]},
              "family_residues": family_residues,
              "first_member_off_saved_orbit": {"step": 1626, "constructed_endpoints": [1630, 1], "saved_endpoints": [953, 0]},
              "scope": "Symbolic identities prove every E>=0 for this explicit chain. General L-3 and parity claims are checked by the separate carry argument. Eleven predecessors are established, not proved maximal. Minimum insertion is relative to this fixed chain; only its first matched member is compared with the saved seed orbit."}
    (ROOT/"results/uniform_plateau_buffers_review.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print("integer maps", integer_maps, "symbolic coefficient identities", result["rational_coefficient_equalities"], "period solutions", len(matches))


if __name__ == "__main__":
    main()
