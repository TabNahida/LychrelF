"""Independent full-support audit, with explicit multiplicity control scope."""

from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
import gzip
import json
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
START = (0, 0, 0, 0, 1, 1, 0, 0)
BITS = tuple(product((0, 1), repeat=8))


@lru_cache(None)
def translations(old, new):
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    answer = []
    for base, one in ((1, 0), (0, 1)):
        sy = hnl*base-hl*one
        high = sy+hnr*one-hr*base
        low4 = sy-4*high+(2*(cnl+cr+dnl)+enl+er)*base-(2*(cl+cnr+dl)+el+enr)*one
        image4 = 2*low4+8*high+4*(cl+cnr+dnr)*one-4*(cnl+cr+dr)*base
        answer.extend((low4, image4))
    return tuple(answer)


def potential(state):
    cl, cr, dl, dr, el, er, hl, hr = state
    return 2*cl-2*cr+6*dl+4*dr+3*el-3*er-hl-4*hr


def carry_controls():
    edges = odd = even = 0
    for old in BITS:
        if old[0] == old[1] and old[2] == old[3]:
            q = 2*old[4]+old[6]-2*old[5]-old[7]
            assert (q+potential(old)) % 5 == 0
            odd += 1
        for new in BITS:
            u, v, w, z = translations(old, new)
            assert u+v+w+z == potential(new)-potential(old)
            edges += 1
            if (new[:4] == (old[1], old[0], old[3], old[2]) and new[4] == new[5] and new[6] == new[7]):
                q = u+w-4*new[6]+4*old[7]+4*old[6]-4*new[7]
                rhs = 5*(-2*old[0]+2*old[1]-4*old[2]-2*old[3]-2*old[4]+2*old[5]+2*old[6]+4*old[7]-3*new[6])
                assert q-3*potential(old) == rhs
                even += 1
    assert potential(START) == 0 and (edges, odd, even) == (65536, 64, 1024)
    return {"edge_pairs": edges, "odd_centers": odd, "even_centers": even}


def input_model(length, parity):
    groups = [[(0, i)] for i in (1, 3, 5, 7)]
    groups += [[(j, i)] for j in range(1, length-1) for i in range(8)]
    terminal = [(0, 1), (2, 3), (4,), (5,), (6,), (7,)] if parity == "odd" else [(4, 5), (6, 7)]
    groups += [[(length-1, i) for i in part] for part in terminal]
    def form(selected):
        path = [[0]*8 for _ in range(length)]
        path[0][4] = 1
        if selected is not None:
            for depth, bit in groups[selected]:
                path[depth][bit] = 1
        if parity == "even":
            path[-1][:4] = [path[-2][j] for j in (1, 0, 3, 2)]
        path = tuple(map(tuple, path))
        last = path[-1]
        if parity == "odd":
            a, c, d, e = -1, 4, -2*last[5]-last[7], 2*last[4]+last[6]
            tail = path
        else:
            old = path[-2]
            u, _, w, _ = translations(old, last)
            a, c, d, e = -7, -2, u-4*last[6]+4*old[7], w+4*old[6]-4*last[7]
            tail = path[:-1]
        for i in range(len(tail)-1, -1, -1):
            u, v, w, z = translations(tail[i-1] if i else START, tail[i])
            a, c, d, e = -3*a+2*c, -2*a-4*c, a*u+c*v+4*d, a*w+c*z+4*e
        return a, c, d, e
    baseline = form(None)
    increments = []
    for i in range(len(groups)):
        row = form(i)
        assert row[:2] == baseline[:2]
        increments.append((row[2]-baseline[2], row[3]-baseline[3]))
    return groups, baseline, increments


def support_bits(baseline, increments, band):
    """Original signed increments, reverse order, one bit per y, OR merges."""
    d0, e0 = baseline[2:]
    assert (d0+e0) % 15 == 0
    rows = {d0: ((d0+e0)//15, 1)}
    remaining_min = sum(min(0, d) for d, _ in increments)
    remaining_max = sum(max(0, d) for d, _ in increments)
    for dd, de in reversed(increments):
        assert dd % 4 == 0 and (dd+de) % 15 == 0
        remaining_min -= min(0, dd)
        remaining_max -= max(0, dd)
        following = {}
        for d, (origin, bits) in rows.items():
            for target, start in ((d, origin), (d+dd, origin+(dd+de)//15)):
                if target+remaining_max < band[0] or target+remaining_min > band[1]:
                    continue
                if target not in following:
                    following[target] = (start, bits)
                else:
                    old_start, old = following[target]
                    low = min(old_start, start)
                    following[target] = (low, (old << (old_start-low)) | (bits << (start-low)))
        rows = following
    return rows


def ordinary_counts(increments):
    counts = Counter({(0, 0): 1})
    for d, e in increments:
        following = Counter(counts)
        for (x, y), n in counts.items():
            following[x+d, y+e] += n
        counts = following
    return counts


def digest(rows):
    return sha256((json.dumps(rows, separators=(",", ":"))+"\n").encode()).hexdigest()


def main():
    path = ROOT/"results/suffix_band_compression.json.gz"
    data = json.loads(gzip.decompress(path.read_bytes()))
    for name, expected in data["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    assert data["status"] == "exact_five_edge_conic_band_compression_certified"
    assert data["row_order"] == ["d", "e", "word_multiplicity"] and data["lattice_index"] == 60
    assert data["lattice_increment_coordinates"] == ["delta_d/4", "(delta_d+delta_e)/15"]
    assert data["canonical_lattice_coset"] == ["d=2 modulo 4", "d+e=0 modulo 15"]
    local = carry_controls()
    summaries = []
    assert len(data["batches"]) == 2
    for saved, parity in zip(data["batches"], ("odd", "even")):
        assert saved["length"] == 5 and saved["parity"] == parity
        groups, baseline, increments = input_model(5, parity)
        assert saved["free_bit_groups"] == [[list(c) for c in g] for g in groups]
        assert saved["baseline"] == list(baseline) and saved["increments"] == [list(v) for v in increments]
        a, c, d0, e0 = baseline
        h, shift = 4*a*a+2*a*c+4*c*c, 2*a+8*c
        band = [-((isqrt(h)+shift)//15), (isqrt(h)-shift)//15]
        assert (saved["row_norm"], saved["J_offset"], saved["band"]) == (h, shift, band)
        assert saved["boolean_variables"] == len(increments)
        width = saved["field_bits"]
        assert width == 8*((len(increments)+8)//8) and width > len(increments)
        vectors = []
        for i, (d, e) in enumerate(increments):
            flag = d < 0
            if flag:
                d0, e0, d, e = d0+d, e0+e, -d, -e
            vectors.append([d//4, (d+e)//15, i, flag])
        vectors.sort(key=lambda v: (-v[0], -abs(v[1]), v[2]))
        assert saved["shifted_baseline"] == [d0, e0] and saved["ordered_vectors"] == vectors
        assert len(saved["stages"]) == len(increments)
        remaining = sum(v[0] for v in vectors)
        for i, (stage, vector) in enumerate(zip(saved["stages"], vectors), 1):
            remaining -= vector[0]
            assert (stage["stage"], stage["original_bit"], stage["remaining_x_maximum"]) == (i, vector[2], remaining)
            assert stage["retained_x_rows"] >= 0 and stage["packed_coefficient_bytes"] >= stage["retained_x_rows"]
        rows = saved["rows"]
        assert rows == sorted(rows) and len({(d, e) for d, e, _ in rows}) == len(rows)
        assert all(n > 0 and band[0] <= d <= band[1] and (15*d+shift)**2 <= h and d % 4 == 2 and (d+e) % 15 == 0 for d, e, n in rows)
        assert digest(rows) == saved["ordered_rows_sha256"]
        independent_support = support_bits(baseline, increments, band)
        encoded, column_totals = {}, Counter()
        for d, e, n in rows:
            y = (d+e)//15
            if d not in encoded:
                encoded[d] = (y, 1)
            else:
                origin, bits = encoded[d]
                assert y >= origin
                encoded[d] = (origin, bits | (1 << (y-origin)))
            column_totals[d] += n
        assert len(encoded) == len(independent_support)
        for d, (origin, bits) in encoded.items():
            low, other = independent_support[d]
            common = min(low, origin)
            assert bits << (origin-common) == other << (low-common)
        assert sum(bits.bit_count() for _, bits in independent_support.values()) == saved["support_size"] == len(rows)
        columns = Counter({baseline[2]: 1})
        for dd, _ in increments:
            following = Counter(columns)
            for d, n in columns.items():
                following[d+dd] += n
            columns = following
        assert column_totals == Counter({d: n for d, n in columns.items() if band[0] <= d <= band[1]})
        assert sum(column_totals.values()) == saved["word_multiplicity"]
        midpoint = len(increments)//2
        left, right = ordinary_counts(increments[:midpoint]), ordinary_counts(increments[midpoint:])
        samples = []
        for i in sorted({j*(len(rows)-1)//16 for j in range(17)}):
            d, e, expected = rows[i]
            target_d, target_e = d-baseline[2], e-baseline[3]
            actual = sum(n*right.get((target_d-x, target_e-y), 0) for (x, y), n in left.items())
            assert actual == expected
            samples.append([i, d, e, actual])
        summaries.append({"parity": parity, "exhaustive_support_size": len(rows),
                          "exact_d_column_totals": len(column_totals), "word_multiplicity": sum(column_totals.values()),
                          "independent_individual_multiplicity_samples": samples})
    _, baseline, increments = input_model(4, "even")
    counts = ordinary_counts(increments)
    rows = sorted([d+baseline[2], e+baseline[3], n] for (d, e), n in counts.items())
    old = json.loads(gzip.decompress((ROOT/"results/dyadic_four_suffixes.json.gz").read_bytes()))
    batch = next(b for b in old["batches"] if (b["length"], b["parity"]) == (4, "even"))
    assert rows == sorted(row[:3] for row in batch["norm_bound_rows"]+batch["conic_rows"])
    control = data["four_edge_even_complete_multiplicity_control"]
    assert (control["support_size"], control["word_multiplicity"], control["ordered_rows_sha256"]) == (len(rows), sum(r[2] for r in rows), digest(rows))
    assert len(rows) == 115076 and sum(r[2] for r in rows) == 4194304
    names = ["results/suffix_band_compression.json.gz", "scripts/validate_suffix_band_compression.py",
             "tests/test_suffix_band_compression.py"]
    report = {"status": "independent_full_band_support_checks_passed", "imports_packing_module_or_producer": False,
              "mod5_local_carry_controls": local, "batches": summaries,
              "complete_four_edge_even_multiplicities_checked": len(rows),
              "five_edge_support_validation": "Exhaustive; independently reconstructed using OR bitsets in reverse signed-variable order.",
              "five_edge_multiplicity_validation": "Every d-column total and seventeen individual MITM samples per parity. Individual five-edge multiplicities are not all recomputed independently; the exact no-carry packing proof supplies the general guarantee.",
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names}}
    (ROOT/"results/suffix_band_compression_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "exhaustive_support": sum(s["exhaustive_support_size"] for s in summaries),
                      "column_totals": sum(s["exact_d_column_totals"] for s in summaries), "MITM_samples": 34,
                      "four_edge_full_multiplicities": len(rows)}))


if __name__ == "__main__":
    main()
