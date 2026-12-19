"""Independent signed transposed support with changing x-grid spacing."""

import gzip
from hashlib import sha256
import json
from math import gcd, isqrt
from pathlib import Path

import validate_dyadic_four_suffixes as raw

ROOT = Path(__file__).resolve().parents[1]
NAME = "results/suffix_seven_support.json.gz"
CHECKPOINT = "results/resolution_checkpoint_verification.json"
CHECKPOINT_SHA = "a4c3fbd3b4ea9b0b521c777ee9eeafef507928d35541f44f866bc3ea7464a2ec"
CAP = 32*1024**2
BYTE_TABLES = {}


def expand(bits, factor):
    if factor == 1:
        return bits
    if factor not in BYTE_TABLES:
        BYTE_TABLES[factor] = tuple(sum(((n >> j) & 1) << (factor*j)
                                        for j in range(8)).to_bytes(factor, "little")
                                   for n in range(256))
    table = BYTE_TABLES[factor]
    return int.from_bytes(b"".join(table[n] for n in bits.to_bytes((bits.bit_length()+7)//8, "little")), "little")


def transposed_support(base, increments, band):
    d0, e0 = base[2:]
    vectors = [(u//4, (u+v)//15) for u, v in reversed(increments)]
    low, high = -((d0-band[0])//4), (band[1]-d0)//4
    remaining_min = sum(min(0, x) for x, _ in vectors)
    remaining_max = sum(max(0, x) for x, _ in vectors)
    rows, step, stages = {0: (0, 1)}, 0, []
    for stage, (dx, dy) in enumerate(vectors, 1):
        remaining_min -= min(0, dx)
        remaining_max -= max(0, dx)
        next_step = gcd(step, abs(dx))
        factor = step//next_step if step else 1
        assert next_step > 0
        lower, upper = -((remaining_max-low)//next_step), (high-remaining_min)//next_step
        following, payload = {}, 0
        for y, (origin, bits) in rows.items():
            bits, origin = expand(bits, factor), origin*factor
            for yy, xx in ((y, origin), (y+dy, origin+dx//next_step)):
                value = bits
                if xx < lower:
                    value >>= lower-xx
                    xx = lower
                if xx > upper:
                    continue
                if value.bit_length() > upper-xx+1:
                    value &= (1 << (upper-xx+1))-1
                if not value:
                    continue
                trailing = (value & -value).bit_length()-1
                value >>= trailing
                xx += trailing
                if yy in following:
                    old_origin, old_bits = following[yy]
                    at = min(xx, old_origin)
                    value = (value << (xx-at)) | (old_bits << (old_origin-at))
                    payload -= (old_bits.bit_length()+7)//8
                    xx = at
                payload += (value.bit_length()+7)//8
                assert payload <= CAP
                following[yy] = xx, value
        rows, step = following, next_step
        stages.append({"stage": stage, "retained_y_rows": len(rows), "x_lattice_step": step,
                       "bit_expansion_factor": factor, "packed_support_bytes": payload})
    return rows, step, stages


def transpose64(values):
    """Exchange every row-index bit with the matching column-index bit."""
    values = list(values)
    assert len(values) == 64 and all(0 <= x < 1 << 64 for x in values)
    for distance in (32, 16, 8, 4, 2, 1):
        mask = ((1 << 64)-1)//((1 << (2*distance))-1)*((1 << distance)-1)
        for first in range(64):
            if first & distance:
                continue
            second = first+distance
            swapped = ((values[first] >> distance) ^ values[second]) & mask
            values[first] ^= swapped << distance
            values[second] ^= swapped
    return values


def transpose_controls():
    for x in range(64):
        for y in range(64):
            values = [0]*64
            values[x] = 1 << y
            expected = [0]*64
            expected[y] = 1 << x
            assert transpose64(values) == expected
    for seed in range(16):
        values = [((i+1)*0x9e3779b97f4a7c15 ^ (seed+3)*0xd6e8feb86659fd93) % (1 << 64) for i in range(64)]
        expected = [sum(((values[x] >> y) & 1) << x for x in range(64)) for y in range(64)]
        assert transpose64(values) == expected
    return {"single_point_tiles": 4096, "dense_tiles": 16}


def transpose_saved(rows, band):
    """Transpose canonical saved fibres in exact 64-by-64 tiles."""
    result, mask = {}, (1 << 64)-1
    for first in range(0, len(rows), 64):
        block = rows[first:first+64]
        entries = []
        for d, e, hexadecimal in block:
            assert d == band[0]+4*(first+len(entries)) and (d+e) % 15 == 0
            entries.append(((d+e)//15, int(hexadecimal, 16)))
        lower = min(u for u, _ in entries)//64*64
        upper = max(u+bits.bit_length() for u, bits in entries)
        for origin in range(lower, upper, 64):
            tile = []
            for u, bits in entries:
                offset = origin-u
                tile.append(((bits >> offset) if offset >= 0 else (bits << -offset)) & mask)
            tile.extend([0]*(64-len(tile)))
            if not any(tile):
                continue
            for y, bits in enumerate(transpose64(tile)):
                if bits:
                    result[origin+y] = result.get(origin+y, 0) | (bits << first)
    return result


def scalar_counts(baseline, increments):
    values = {baseline[2]: 1}
    for u, _ in reversed(increments):
        following = dict(values)
        for d, count in values.items():
            following[d+u] = following.get(d+u, 0)+count
        values = following
    assert sum(values.values()) == 1 << len(increments)
    return values


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    data = json.loads(gzip.decompress((ROOT/NAME).read_bytes()))
    assert data["status"] == "complete_seven_edge_affine_band_support_certified"
    assert (data["checkpoint"], data["checkpoint_sha256"]) == (CHECKPOINT, CHECKPOINT_SHA)
    for path, expected in data["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    assert data["row_schema"] == ["d", "minimum_e", "support_bits_hex"]
    assert data["individual_form_multiplicities_saved"] is False
    controls, checks = transpose_controls(), []
    for batch in data["batches"]:
        parity = batch["parity"]
        cells, baseline, increments = raw.symbolic_columns(7, parity)
        assert batch["baseline"] == list(baseline) and batch["increments"] == [list(v) for v in increments]
        assert len(cells) == batch["free_bits"] == (50 if parity == "odd" else 46)
        assert batch["all_word_assignments"] == 1 << len(cells)
        a, c, d0, e0 = baseline
        h, shift = 4*a*a+2*a*c+4*c*c, 2*a+8*c
        root = isqrt(h)
        raw_band = [-((root+shift)//15), (root-shift)//15]
        band = [raw_band[0]+(d0-raw_band[0]) % 4, raw_band[1]-(raw_band[1]-d0) % 4]
        assert (batch["H"], batch["linear_shift"], batch["raw_nonpositive_band"], batch["band"]) == (h, shift, raw_band, band)
        assert batch["packed_payload_cap_bytes"] == CAP and batch["complete"] is True
        fixed_ids = [i for i, (u, _) in enumerate(increments) if (u//4) % 2] if parity == "odd" else []
        assert fixed_ids == batch["conditioned_original_bits"] == ([2, 8, 10] if parity == "odd" else [])
        assert len(batch["partitions"]) == 1 << len(fixed_ids)
        full_transposed, partition_checks, peak = {}, [], 0
        for mask, claimed in enumerate(batch["partitions"]):
            assert claimed["mask"] == mask and claimed["complete"] is True
            assert claimed["order"] == "dyadic" and claimed["prefix_lattice_compression"] is True
            assert claimed["packed_payload_cap_bytes"] == CAP
            assert len(claimed["stages"]) == len(increments)-len(fixed_ids)
            assert claimed["peak_packed_frontier_bytes"] == max(row["packed_support_bytes"] for row in claimed["stages"]) <= CAP
            fixed = {i: (mask >> j) & 1 for j, i in enumerate(fixed_ids)}
            assert claimed["fixed_bits"] == [[i, v] for i, v in sorted(fixed.items())]
            conditioned, remaining = list(baseline), []
            for i, (u, v) in enumerate(increments):
                if i in fixed:
                    conditioned[2] += fixed[i]*u
                    conditioned[3] += fixed[i]*v
                else:
                    remaining.append((u, v))
            if parity == "odd":
                assert all((u//4) % 2 == ((u+v)//15) % 2 == 0 for u, v in remaining)
            grid, step, stages = transposed_support(conditioned, remaining, band)
            count = sum(bits.bit_count() for _, bits in grid.values())
            assert count == claimed["support_size"]
            this_peak = max(row["packed_support_bytes"] for row in stages)
            peak = max(peak, this_peak)
            for y, (origin, bits) in grid.items():
                u = (conditioned[2]+conditioned[3])//15+y
                d = conditioned[2]+4*step*origin
                assert d >= band[0] and (d-band[0]) % 4 == 0
                value = expand(bits, step) << ((d-band[0])//4)
                full_transposed[u] = full_transposed.get(u, 0) | value
            assert sum((bits.bit_length()+7)//8 for bits in full_transposed.values()) <= CAP
            partition_checks.append({"mask": mask, "conditioned_baseline": conditioned,
                                     "complete_support_size": count, "final_x_lattice_step": step,
                                     "peak_packed_frontier_bytes": this_peak, "stages": stages})
        assert len(batch["rows"]) == (band[1]-band[0])//4+1
        assert all(int(bits, 16) > 0 and int(bits, 16) & 1 and hex(int(bits, 16)) == bits for _, _, bits in batch["rows"])
        # Exact equality of every transposed bit checks the whole support.
        assert transpose_saved(batch["rows"], band) == full_transposed
        support_size = sum(bits.bit_count() for bits in full_transposed.values())
        assert support_size == batch["support_size"] == (167820093 if parity == "odd" else 37639011)
        canonical_payload = sum((int(bits, 16).bit_length()+7)//8 for _, _, bits in batch["rows"])
        assert canonical_payload == batch["union_packed_bytes"] <= CAP
        for attempt in batch["failed_and_comparison_routes"]:
            if not attempt["complete"]:
                assert attempt["attempted_partial_payload_bytes"] > CAP
                assert len(attempt["complete_stages"])+1 == attempt["failed_stage"]
                assert all(row["packed_support_bytes"] <= CAP for row in attempt["complete_stages"])
        if parity == "odd":
            for count in (2, 4, 8):
                attempts = [row for row in batch["failed_and_comparison_routes"] if row.get("partition_count") == count]
                assert [row["partition_index"] for row in attempts] == list(range(count))
                assert all(not row["complete"] for row in attempts)
                pieces = [row["band"] for row in attempts]
                assert pieces[0][0] == band[0] and pieces[-1][1] == band[1]
                assert all(pieces[i][1]+4 == pieces[i+1][0] for i in range(count-1))
        counts = scalar_counts(baseline, increments)
        band_counts = [[d, counts.get(d, 0)] for d in range(band[0], band[1]+1, 4)]
        assert band_counts == batch["column_word_counts"]
        words = sum(count for _, count in band_counts)
        assert words == batch["word_multiplicity"]
        assert batch["word_count_field_bits"] == len(cells)+1
        A, bound = (8388608, 8388608) if parity == "odd" else (2097152, 2097152)
        endpoints = []
        for d, low, hexadecimal in batch["rows"]:
            assert (d+shift//15) % 4 == 0
            r = (d+shift//15)//4
            for e in (low, low+15*(int(hexadecimal, 16).bit_length()-1)):
                u = (d+e)//15
                endpoints.append((r, u, e))
                bound = max(bound, abs(12*r*r-27*r*u+18*u*u-A))
        arithmetic = {"Q_constant_A": A, "absolute_Q_interval_bound": bound, "trial_factor_limit": isqrt(bound),
                      **{name+"_range": [min(row[i] for row in endpoints), max(row[i] for row in endpoints)]
                         for i, name in enumerate(("r", "u", "e"))}}
        assert arithmetic == batch["arithmetic_bounds"]
        check = {"parity": parity, "complete_support_size": support_size, "d_columns": len(band_counts),
                 "word_multiplicity": words, "global_scalar_columns": len(counts),
                 "transposed_peak_packed_bytes": peak, "canonical_union_bytes": canonical_payload,
                 "transposed_union_bytes": sum((bits.bit_length()+7)//8 for bits in full_transposed.values()),
                 "partitions": partition_checks, "arithmetic_bounds": arithmetic}
        checks.append(check)
        print(json.dumps({k: v for k, v in check.items() if k != "partitions"}), flush=True)
    totals = {"support_size": sum(row["complete_support_size"] for row in checks),
              "word_multiplicity": sum(row["word_multiplicity"] for row in checks),
              "all_word_assignments": 2**50+2**46}
    assert totals == data["totals"]
    sources = [NAME, CHECKPOINT, "scripts/validate_suffix_seven_support.py",
               "scripts/validate_dyadic_four_suffixes.py", "docs/suffix-seven-support.md"]
    report = {"status": "complete_seven_edge_support_independently_verified",
              "imports_new_producer_or_support_module": False,
              "checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
              "method": "Raw symbolic affine inputs; reverse signed, transposed prefix-x-lattice support; exact full bit-matrix equality; independent integer scalar counts.",
              "all_support_bits_compared": True, "bit_transpose_controls": controls,
              "batches": checks, "totals": totals, "packed_frontier_cap_bytes": CAP,
              "scope": "Complete seven-edge nonpositive support and all band word totals; no integer-center or digit classification.",
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}}
    (ROOT/"results/suffix_seven_support_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "totals": totals}))


if __name__ == "__main__":
    main()
