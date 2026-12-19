"""Independently replay all six-edge conics by quadratic-root factor sieving.

Neither the Python producer nor its C++ trial-factorization helper is
imported. Signed anchors use rational transfer matrices; all modular
orbits are fully reconstructed, and every C++ output column is compared.
"""

from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
NAME = "results/suffix_six_conics.json.gz"
OUTPUT = "results/suffix_six_conics_validation.json"
SUPPORT = "results/suffix_six_support.json.gz"
CHECKPOINT = "results/extension_checkpoint_verification.json"
CHECKPOINT_SHA = "bde7ef5c51a2d3f2ead1782501652d6a930a4bfa1ff779450e682bdb1ac3d043"
SOURCE = "scripts/suffix_six_conic_verify.cpp"
MODULI = [8, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
          53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
          113, 127, 131, 137, 139, 149, 151, 167, 173]
FLAGS = ["-O3", "-std=c++17"]


def hash_file(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def multiply(left, right):
    return [[sum(x*y for x, y in zip(row, column)) for column in zip(*right)] for row in left]


def index_weights():
    transfer = [[0, 1, 0], [0, 0, 1], [64, 12, -3]]
    inverse = [[Fraction(-3, 16), Fraction(3, 64), Fraction(1, 64)], [1, 0, 0], [0, 1, 0]]
    identity = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    assert multiply(transfer, inverse) == multiply(inverse, transfer) == identity
    weights = {0: identity[0]}
    for limit, direction, factor in ((18, 1, transfer), (12, -1, inverse)):
        matrix = identity
        for index in range(1, limit+1):
            matrix = multiply(matrix, factor)
            weights[direction*index] = matrix[0]
    return weights


def tsv(path):
    result = []
    for line in path.read_text().splitlines():
        row = line.split()
        result.append([row[0], *[int(value) for value in row[1:]]])
    return result


def main():
    assert hash_file(CHECKPOINT) == CHECKPOINT_SHA
    data = json.loads(gzip.decompress((ROOT/NAME).read_bytes()))
    assert data["status"] == "nonpositive_six_edge_conics_certified"
    assert (data["checkpoint"], data["checkpoint_sha256"]) == (CHECKPOINT, CHECKPOINT_SHA)
    for source, expected in data["sources_sha256"].items():
        assert hash_file(source) == expected, source
    assert data["moduli"] == MODULI and data["orbit_cap"] == 10000
    assert data["signed_anchor_probe_range"] == [-12, 18]
    assert data["candidate_row_schema"] == ["parity", "d", "e", "n", "base"]
    assert data["prior_survivor_row_schema"] == ["parity", "d", "e", "Z_odd", "target"]
    assert data["suffix_length"] == 6 and data["all_nonnegative_indices_covered"] is True
    assert data["numeric_digit_feasibility_checked"] is False
    assert data["compiler"]["source"] == "scripts/suffix_six_conic_stream.cpp"
    assert data["compiler"]["source_sha256"] == hash_file(data["compiler"]["source"])
    assert data["compiler"]["flags"] == FLAGS and data["compiler"]["assertions_enabled"] is True
    support = json.loads(gzip.decompress((ROOT/SUPPORT).read_bytes()))
    assert support["status"] == "complete_six_edge_affine_band_support_certified"
    weights = index_weights()
    signed, support_lines, anchor_lines, bounds, form_counts = [], [], [], [], {}
    for batch in support["batches"]:
        parity = batch["parity"]
        a, c = (2339, -16286) if parity == "odd" else (-8143, 2902)
        assert batch["baseline"][:2] == [a, c]
        extrema, max_c, max_d = [], 0, 0
        A, max_q = (524288, 524288) if parity == "odd" else (131072, 131072)
        for d, e, hexadecimal in batch["rows"]:
            bits = int(hexadecimal, 16)
            assert bits > 0 and bits & 1 and hex(bits) == hexadecimal
            form_counts[(parity, d)] = bits.bit_count()
            support_lines.append(f"{parity} {d} {e} {hexadecimal[2:]}\n")
            initial = [a+10*c+16*d, 9*a+26*c+64*d, 49*a+170*c+256*d]
            values = {n: sum(x*y for x, y in zip(weight, initial)) for n, weight in weights.items()}
            anchors = [[int(values[n]), n] for n in sorted(values) if Fraction(values[n]).denominator == 1]
            assert len(anchors) == len({target for target, _ in anchors})
            signed.append({"parity": parity, "d": d, "values": anchors})
            anchor_lines.append(f"{parity} {d} {len(anchors)}"+
                                "".join(f" {target} {n}" for target, n in anchors)+"\n")
            max_c = max(max_c, *(abs(values[n]) for n in range(19)))
            for ee in (e, e+15*(bits.bit_length()-1)):
                assert (2*a+8*c) % 15 == 0 and (d+(2*a+8*c)//15) % 4 == 0
                assert (d+ee) % 15 == 0
                r, u = (d+(2*a+8*c)//15)//4, (d+ee)//15
                extrema.append((d, ee, r, u))
                q = 12*r*r-27*r*u+18*u*u-A
                max_q = max(max_q, abs(q))
                initial_d = [-2*a-4*c+16*ee, -18*a-52*c+64*ee, 30*a-84*c+256*ee]
                max_d = max(max_d, *(abs(sum(x*y for x, y in zip(weights[n], initial_d))) for n in range(19)))
        bound = {name+"_range": [min(row[i] for row in extrema), max(row[i] for row in extrema)]
                 for i, name in enumerate(("d", "e", "r", "u"))}
        bound.update({"parity": parity, "absolute_Q_upper_bound": max_q,
                      "maximum_absolute_C_0_through_18": max_c,
                      "maximum_absolute_D_0_through_18": max_d,
                      "candidate_norm_upper_bound": 8*max_d**2+29*max_d+38})
        assert max_q < 625000000 and max_d < 10**17 and bound["candidate_norm_upper_bound"] < 2**127
        bounds.append(bound)
    assert signed == data["signed_anchors"] and bounds == data["integer_bounds"]
    compiler = subprocess.check_output(["c++", "--version"], text=True).strip()
    with TemporaryDirectory(prefix="suffix-six-verify-", dir="/tmp") as directory:
        folder = Path(directory)
        support_input, anchor_input = folder/"support.txt", folder/"anchors.txt"
        support_input.write_text("".join(support_lines))
        anchor_input.write_text("".join(anchor_lines))
        assert {"support": sha256(support_input.read_bytes()).hexdigest(),
                "anchors": sha256(anchor_input.read_bytes()).hexdigest()} == data["helper_input_sha256"]
        binary, prefix = folder/"helper", folder/"verification"
        subprocess.run(["c++", *FLAGS, str(ROOT/SOURCE), "-o", str(binary)], check=True)
        run = subprocess.run([str(binary), str(support_input), str(anchor_input), str(prefix)],
                             text=True, capture_output=True, check=True)
        print(run.stderr, end="", flush=True)
        columns = tsv(Path(str(prefix)+".columns.tsv"))
        candidates = sorted(tsv(Path(str(prefix)+".candidates.tsv")))
        prior = sorted(tsv(Path(str(prefix)+".prior.tsv")))
        unresolved = sorted(tsv(Path(str(prefix)+".unresolved.tsv")))
    assert candidates == data["candidate_forms"] and prior == data["prior_survivor_incidences"]
    assert unresolved == data["unresolved"] == []
    expected_columns = [[row["parity"], row["d"], row["forms"], row["signed_targets"],
                         row["anchor_hits"], row["candidates"], row["unresolved"], *row["excluded_by_modulus"]]
                        for row in data["columns"]]
    assert columns == expected_columns and len(columns) == len(form_counts) == 1586
    assert {(row[0], row[1]): row[2] for row in columns} == form_counts
    # Every certificate orbit is replayed to its first return, including
    # orbits with no exclusion incidences. Digests are audit aids, not proofs.
    orbit_keys, replayed = set(), []
    for row in data["modular_orbits"]:
        p, start = row["modulus"], tuple(row["initial_state"])
        assert p in MODULI and all(0 <= value < p for value in start)
        key = (p, *start)
        assert key not in orbit_keys
        orbit_keys.add(key)
        values, packed, seen, state, complete = 0, bytearray(), set(), start, False
        for count in range(1, 10001):
            assert state not in seen
            seen.add(state)
            values |= 1 << state[0]
            packed.extend(struct.pack("<HHH", *state))
            x, y, z = state
            state = (y, z, (-3*z+12*y+64*x) % p)
            if state == start:
                complete = True
                break
        assert (row["period"], row["complete"], row["closing_state"]) == (count, complete, list(state))
        assert row["values_hex"] == hex(values) and row["states_sha256"] == sha256(packed).hexdigest()
        assert row["state_encoding"] == "concatenated little-endian uint16 triples, before each step"
        replayed.append((p, start, count, complete, values))
    used, repeated, ignored = set(), 0, 0
    columns_by_key = {}
    for row in data["columns"]:
        parity, d = row["parity"], row["d"]
        columns_by_key[parity, d] = row
        a, c = (2339, -16286) if parity == "odd" else (-8143, 2902)
        initial = (a+10*c+16*d, 9*a+26*c+64*d, 49*a+170*c+256*d)
        assert len(row["orbit_ids"]) == len(MODULI)
        for p, identity, excluded in zip(MODULI, row["orbit_ids"], row["excluded_by_modulus"]):
            modulus, start, count, complete, _ = replayed[identity]
            assert modulus == p and start == tuple(value % p for value in initial)
            assert complete or excluded == 0
            repeated += count
            ignored += not complete
            used.add(identity)
        assert row["signed_targets"] == row["anchor_hits"]+row["unresolved"]+sum(row["excluded_by_modulus"])
    assert used == set(range(len(replayed)))
    pairs = sorted({(n, base) for _, _, _, n, base in candidates})
    assert [list(pair) for pair in pairs] == data["numeric_candidate_pairs"]
    # Recheck the finite candidates using unbounded Python integers.
    for parity, d, e, n, base in candidates:
        assert 0 <= n <= 18 and base >= 2 and base % 16 == 2
        a, c = (2339, -16286) if parity == "odd" else (-8143, 2902)
        C = sum(x*y for x, y in zip(weights[n], [a+10*c+16*d, 9*a+26*c+64*d, 49*a+170*c+256*d]))
        D = sum(x*y for x, y in zip(weights[n], [-2*a-4*c+16*e, -18*a-52*c+64*e, 30*a-84*c+256*e]))
        assert C*base+D == 0
        norm = 8*base*base+29*base+38
        assert norm % (1 << (2*n+4)) == 0
    residuals = []
    for parity, d, e, Z, target in prior:
        ids = columns_by_key[parity, d]["orbit_ids"]
        assert Z > 0 and Z % target == 0
        assert all(not replayed[i][3] or (replayed[i][4] >> (target % replayed[i][0])) & 1 for i in ids[:36])
        excluding = next(replayed[i][0] for i in ids[36:]
                         if replayed[i][3] and not (replayed[i][4] >> (target % replayed[i][0])) & 1)
        residuals.append([parity, d, e, Z, target, excluding])
    triples = sorted({(parity, d, target) for parity, d, _, _, target in prior})
    assert [list(row) for row in triples] == data["prior_survivor_column_targets"]
    # The added primes are exactly the next two splitting primes after 151.
    splitting = [p for p in range(152, 174) if all(p % q for q in range(2, int(p**0.5)+1))
                 and pow(-15, (p-1)//2, p) == 1]
    assert splitting == [167, 173]
    split_controls = []
    for p in splitting:
        root = next(x for x in range(p) if x*x % p == -15 % p)
        eigenvalues = [4, (-7+root)*pow(2, -1, p) % p, (-7-root)*pow(2, -1, p) % p]
        assert len(set(eigenvalues)) == 3 and all(eigenvalues)
        periods = sorted({count for modulus, _, count, complete, _ in replayed if modulus == p and complete})
        assert all((p-1) % count == 0 for count in periods)
        split_controls.append({"prime": p, "sqrt_minus_15": root, "eigenvalues": eigenvalues,
                               "actual_periods": periods,
                               "excluded_incidences": sum(row[-1] == p for row in residuals),
                               "excluded_column_targets": len({(row[0], row[1], row[4]) for row in residuals if row[-1] == p})})
    totals = dict(zip(("forms", "signed_divisor_targets", "anchor_hits", "candidate_forms", "unresolved"),
                      (sum(row[j] for row in columns) for j in range(2, 7))))
    totals.update({"columns": len(columns), "numeric_candidate_pairs": len(pairs),
                   "pairs_above_96963": sum(base > 96963 for _, base in pairs),
                   "prior_survivor_incidences": len(prior), "prior_survivor_column_targets": len(triples),
                   "unique_modular_orbits": len(replayed), "unique_orbit_states": sum(row[2] for row in replayed),
                   "incomplete_orbits_ignored": ignored, "repeated_orbit_states": repeated,
                   "excluded_by_modulus": [sum(row[7+i] for row in columns) for i in range(len(MODULI))]})
    assert totals == data["totals"]
    assert (totals["forms"], totals["signed_divisor_targets"], totals["anchor_hits"],
            totals["candidate_forms"], len(pairs), len(prior), len(triples), ignored) == (
                10719007, 395516106, 607930, 2400, 739, 23, 17, 0)
    sources = [NAME, CHECKPOINT, SUPPORT, SOURCE, "scripts/validate_suffix_six_conics.py",
               "results/suffix_six_support_validation.json", "results/suffix_primitive_conics_validation.json",
               "results/dyadic_index_isometry_validation.json", "docs/suffix-six-conics.md"]
    report = {"status": "nonpositive_six_edge_conics_independently_verified",
              "checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
              "imports_producer": False, "every_supported_form_replayed": True,
              "every_signed_divisor_target_replayed": True, "every_modular_orbit_replayed": True,
              "raw_primitive_constant_reconstructed_at_every_supported_point": True,
              "independent_factorization": "Quadratic roots in each u-fibre for all primes 5 through 25000; remove 2, prove 3 absent, reconstruct factors and raw primitive constants.",
              "totals": totals, "splitting_prime_controls": split_controls,
              "prior_survivors_with_first_excluding_modulus": residuals,
              "integer_bounds": bounds,
              "compiler": {"command": "c++", "version": compiler, "flags": FLAGS,
                           "source": SOURCE, "source_sha256": hash_file(SOURCE),
                           "binary_location": "temporary directory below /tmp; compiled for each run",
                           "assertions_enabled": True},
              "scope": "All nonnegative hierarchy indices are arithmetically reduced to exactly the saved 739 index/base pairs. Digit feasibility is delegated to a separate complete numeric classifier; no Lychrel existence or novelty is claimed.",
              "sources_sha256": {source: hash_file(source) for source in sources}}
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "totals": totals, "splitting_prime_controls": split_controls}))


if __name__ == "__main__":
    main()
