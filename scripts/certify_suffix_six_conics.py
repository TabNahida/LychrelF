"""Certify every nonpositive six-edge conic by streamed exact arithmetic.

The C++ producer factors each supported form separately. Only 1,586 compact
fibres, signed anchors, closed modular orbits, and surviving forms are saved.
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
CHECKPOINT = "results/extension_checkpoint_verification.json"
CHECKPOINT_SHA = "bde7ef5c51a2d3f2ead1782501652d6a930a4bfa1ff779450e682bdb1ac3d043"
SUPPORT = "results/suffix_six_support.json.gz"
OUTPUT = "results/suffix_six_conics.json.gz"
SOURCE = "scripts/suffix_six_conic_stream.cpp"
FLAGS = ["-O3", "-std=c++17"]
MODULI = [8, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
          53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
          113, 127, 131, 137, 139, 149, 151, 167, 173]
PREREQUISITES = {
    "results/suffix_six_support_validation.json": "complete_six_edge_support_independently_verified",
    "results/suffix_primitive_conics.json": "universal_primitive_suffix_conic_identities_certified",
    "results/suffix_primitive_conics_validation.json": "universal_primitive_suffix_conics_independently_verified",
    "results/dyadic_index_isometry.json": "all_integer_index_isometry_certified",
    "results/dyadic_index_isometry_validation.json": "independent_index_isometry_checks_passed",
}


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def recurrence(initial):
    values = {n: Fraction(value) for n, value in enumerate(initial)}
    for n in range(3, 19):
        values[n] = 64*values[n-3]+12*values[n-2]-3*values[n-1]
    for n in range(-1, -13, -1):
        values[n] = (values[n+3]+3*values[n+2]-12*values[n+1])/64
    return values


def signed_anchors(a, c, d):
    values = recurrence([a+10*c+16*d, 9*a+26*c+64*d, 49*a+170*c+256*d])
    anchors = [[int(value), n] for n, value in sorted(values.items()) if value.denominator == 1]
    assert len({target for target, _ in anchors}) == len(anchors)
    assert all(abs(target) < 2**63 for target, _ in anchors)
    return anchors


def integer_bounds(batch):
    a, c = batch["baseline"][:2]
    shift, constant = (2*a+8*c)//15, 524288 if batch["parity"] == "odd" else 131072
    endpoints, largest_q, largest_c, largest_d = [], constant, 0, 0
    for d, low, hexadecimal in batch["rows"]:
        high = low+15*(int(hexadecimal, 16).bit_length()-1)
        cv = recurrence([a+10*c+16*d, 9*a+26*c+64*d, 49*a+170*c+256*d])
        largest_c = max(largest_c, *(abs(int(cv[n])) for n in range(19)))
        for e in (low, high):
            r, u = (d+shift)//4, (d+e)//15
            endpoints.append([d, e, r, u])
            largest_q = max(largest_q, abs(12*r*r-27*r*u+18*u*u-constant))
            dv = recurrence([-2*a-4*c+16*e, -18*a-52*c+64*e, 30*a-84*c+256*e])
            largest_d = max(largest_d, *(abs(int(dv[n])) for n in range(19)))
    result = {name+"_range": [min(row[i] for row in endpoints), max(row[i] for row in endpoints)]
              for i, name in enumerate(("d", "e", "r", "u"))}
    result.update({"parity": batch["parity"], "absolute_Q_upper_bound": largest_q,
                   "maximum_absolute_C_0_through_18": largest_c,
                   "maximum_absolute_D_0_through_18": largest_d,
                   "candidate_norm_upper_bound": 8*largest_d**2+29*largest_d+38})
    assert largest_q < 25000**2 and largest_d < 10**17
    assert result["candidate_norm_upper_bound"] < 2**127
    return result


def closed_orbit(modulus, initial):
    state, bits, packed, period = tuple(initial), 0, bytearray(), 0
    while period < 10000:
        packed.extend(struct.pack("<HHH", *state))
        bits |= 1 << state[0]
        state = (state[1], state[2], (64*state[0]+12*state[1]-3*state[2]) % modulus)
        period += 1
        if state == tuple(initial):
            return {"modulus": modulus, "initial_state": initial, "period": period,
                    "complete": True, "closing_state": list(state), "values_hex": hex(bits),
                    "state_encoding": "concatenated little-endian uint16 triples, before each step",
                    "states_sha256": sha256(packed).hexdigest()}
    return {"modulus": modulus, "initial_state": initial, "period": period, "complete": False,
            "closing_state": list(state), "values_hex": hex(bits),
            "state_encoding": "concatenated little-endian uint16 triples, before each step",
            "states_sha256": sha256(packed).hexdigest()}


def read_rows(path):
    return [[parts[0], *map(int, parts[1:])]
            for line in path.read_text().splitlines() if (parts := line.split())]


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    support = json.loads(gzip.decompress((ROOT/SUPPORT).read_bytes()))
    assert support["status"] == "complete_six_edge_affine_band_support_certified"
    for path, status in PREREQUISITES.items():
        data = json.loads((ROOT/path).read_text())
        assert data["status"] == status
        for source, expected in data.get("sources_sha256", data.get("source_sha256", {})).items():
            assert digest(source) == expected, source
    for path, expected in support["sources_sha256"].items():
        assert digest(path) == expected, path
    anchors, bounds = [], []
    for batch in support["batches"]:
        a, c = batch["baseline"][:2]
        bounds.append(integer_bounds(batch))
        anchors.extend({"parity": batch["parity"], "d": d, "values": signed_anchors(a, c, d)}
                       for d, _, _ in batch["rows"])
    compiler = subprocess.check_output(["c++", "--version"], text=True).strip()
    with TemporaryDirectory(prefix="suffix-six-conics-", dir="/tmp") as directory:
        folder = Path(directory)
        support_input, anchor_input = folder/"support.txt", folder/"anchors.txt"
        support_input.write_text("".join(f'{batch["parity"]} {d} {e} {bits[2:]}\n'
                                       for batch in support["batches"] for d, e, bits in batch["rows"]))
        anchor_input.write_text("".join(f'{row["parity"]} {row["d"]} {len(row["values"])}'
                                      +"".join(f" {target} {n}" for target, n in row["values"])+"\n"
                                      for row in anchors))
        helper, prefix = folder/"helper", folder/"reduction"
        subprocess.run(["c++", *FLAGS, str(ROOT/SOURCE), "-o", str(helper)], check=True)
        run = subprocess.run([str(helper), str(support_input), str(anchor_input), str(prefix)],
                             text=True, capture_output=True, check=True)
        print(run.stderr, end="", flush=True)
        columns = read_rows(Path(str(prefix)+".columns.tsv"))
        candidates = sorted(read_rows(Path(str(prefix)+".candidates.tsv")))
        prior = sorted(read_rows(Path(str(prefix)+".prior.tsv")))
        unresolved = sorted(read_rows(Path(str(prefix)+".unresolved.tsv")))
        input_hashes = {"support": sha256(support_input.read_bytes()).hexdigest(),
                        "anchors": sha256(anchor_input.read_bytes()).hexdigest()}
    expected_columns = [(batch["parity"], d) for batch in support["batches"] for d, _, _ in batch["rows"]]
    assert [tuple(row[:2]) for row in columns] == expected_columns
    assert all(len(row) == 7+len(MODULI) for row in columns)
    counts = dict(zip(("forms", "signed_divisor_targets", "anchor_hits", "candidate_forms", "unresolved"),
                      (sum(row[j] for row in columns) for j in range(2, 7))))
    assert list(counts.values()) == [10719007, 395516106, 607930, 2400, 0]
    assert len(candidates) == len(set(map(tuple, candidates))) == counts["candidate_forms"]
    assert unresolved == [] and len(prior) == 23
    triples = sorted({(parity, d, target) for parity, d, _, _, target in prior})
    assert len(triples) == 17
    pairs = sorted({(n, base) for _, _, _, n, base in candidates})
    assert len(pairs) == 739 and sum(base > 96963 for _, base in pairs) == 74
    orbit_records, cache, expanded = [], {}, []
    for row in columns:
        parity, d = row[:2]
        a, c = (2339, -16286) if parity == "odd" else (-8143, 2902)
        initials = [a+10*c+16*d, 9*a+26*c+64*d, 49*a+170*c+256*d]
        ids = []
        for p in MODULI:
            key = (p, *(value % p for value in initials))
            if key not in cache:
                cache[key] = len(orbit_records)
                orbit_records.append(closed_orbit(p, list(key[1:])))
            ids.append(cache[key])
        assert row[3] == row[4]+row[6]+sum(row[7:])
        assert all(orbit_records[index]["complete"] or count == 0
                   for index, count in zip(ids, row[7:]))
        expanded.append({"parity": parity, "d": d, "forms": row[2], "signed_targets": row[3],
                         "anchor_hits": row[4], "candidates": row[5], "unresolved": row[6],
                         "excluded_by_modulus": row[7:], "orbit_ids": ids})
    counts.update({"columns": len(columns), "numeric_candidate_pairs": len(pairs),
                   "pairs_above_96963": sum(base > 96963 for _, base in pairs),
                   "prior_survivor_incidences": len(prior), "prior_survivor_column_targets": len(triples),
                   "unique_modular_orbits": len(orbit_records),
                   "unique_orbit_states": sum(x["period"] for x in orbit_records),
                   "incomplete_orbits_ignored": sum(not orbit_records[i]["complete"]
                                                   for row in expanded for i in row["orbit_ids"]),
                   "repeated_orbit_states": sum(orbit_records[i]["period"]
                                                for row in expanded for i in row["orbit_ids"]),
                   "excluded_by_modulus": [sum(row[7+i] for row in columns) for i in range(len(MODULI))]})
    assert counts["incomplete_orbits_ignored"] == 0
    sources = [CHECKPOINT, SUPPORT, *PREREQUISITES, SOURCE,
               "scripts/certify_suffix_six_conics.py", "docs/suffix-six-conics.md"]
    report = {"status": "nonpositive_six_edge_conics_certified", "suffix_length": 6,
              "checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
              "candidate_row_schema": ["parity", "d", "e", "n", "base"],
              "candidate_forms": candidates, "numeric_candidate_pairs": [list(row) for row in pairs],
              "unresolved": unresolved, "columns": expanded, "totals": counts,
              "signed_anchor_probe_range": [-12, 18], "signed_anchors": anchors,
              "signed_anchor_zero_policy": "Retained as exact anchors, but no divisor target is zero.",
              "moduli": MODULI, "orbit_cap": 10000, "modular_orbits": orbit_records,
              "prior_survivor_row_schema": ["parity", "d", "e", "Z_odd", "target"],
              "prior_survivor_incidences": prior,
              "prior_survivor_column_targets": [list(row) for row in triples],
              "integer_bounds": bounds, "helper_input_sha256": input_hashes,
              "compiler": {"command": "c++", "version": compiler, "flags": FLAGS,
                           "source": SOURCE, "source_sha256": digest(SOURCE),
                           "binary_location": "temporary directory below /tmp; compiled for each run",
                           "assertions_enabled": True},
              "all_nonnegative_indices_covered": True, "numeric_digit_feasibility_checked": False,
              "scope": "Complete arithmetic reduction of all 10,719,007 supported nonpositive six-edge forms to 739 index/base pairs. Closed modular orbits exclude targets at every nonnegative index; exact signed anchors plus index isometry leave the saved pairs. Numeric digit feasibility and Lychrel existence are outside this artifact.",
              "sources_sha256": {path: digest(path) for path in sources}}
    (ROOT/OUTPUT).write_bytes(gzip.compress((json.dumps(report, separators=(",", ":"))+"\n").encode(), mtime=0))
    print(json.dumps({"status": report["status"], "totals": counts}))


if __name__ == "__main__":
    main()
