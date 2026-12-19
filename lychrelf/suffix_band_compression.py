"""Exact affine Boolean multiplicities in a requested canonical d band.

Rows are packed polynomials, not floating-point arrays. The lattice
preconditions are checked; no claim of carry feasibility follows from
membership in the affine support.
"""


def compress_band(baseline, increments, minimum_d, maximum_d):
    """Return every (d,e,multiplicity) in the inclusive band.

    baseline is (a,c,d,e). Each increment is (delta_d,delta_e), with
    delta_d divisible by four and delta_d+delta_e divisible by fifteen.
    Every Boolean variable is independent, including identical or zero
    increments. Empty support is valid.
    """
    if len(baseline) != 4 or any(type(v) is not int for v in baseline):
        raise ValueError("an integer canonical baseline is required")
    if any(type(v) is not int for v in (minimum_d, maximum_d)) or minimum_d > maximum_d:
        raise ValueError("an ordered inclusive integer band is required")
    increments = tuple(tuple(v) for v in increments)
    for change in increments:
        if (len(change) != 2 or any(type(v) is not int for v in change)
                or change[0] % 4 or sum(change) % 15):
            raise ValueError("each increment must belong to the index-sixty lattice")
    bits = len(increments)
    field_bits = 8*((bits+8)//8)
    field_bytes, field_mask = field_bits//8, (1 << field_bits)-1
    d0, e0 = baseline[2:]
    vectors = []
    for index, (d, e) in enumerate(increments):
        complemented = d < 0
        if complemented:
            d0, e0 = d0+d, e0+e
            d, e = -d, -e
        vectors.append((d//4, (d+e)//15, index, complemented))
    vectors.sort(key=lambda v: (-v[0], -abs(v[1]), v[2]))
    minimum_x = -((d0-minimum_d)//4)
    maximum_x = (maximum_d-d0)//4
    remaining_x = sum(v[0] for v in vectors)
    rows, stages = {0: (0, 1)}, []
    if not increments and not minimum_d <= d0 <= maximum_d:
        rows = {}
    for stage, (dx, dy, index, complemented) in enumerate(vectors, 1):
        remaining_x -= dx
        lower, upper = max(0, minimum_x-remaining_x), maximum_x
        following = {}
        for x, (origin, polynomial) in rows.items():
            for new_x, new_origin in ((x, origin), (x+dx, origin+dy)):
                if not lower <= new_x <= upper:
                    continue
                if new_x not in following:
                    following[new_x] = (new_origin, polynomial)
                else:
                    old_origin, old = following[new_x]
                    origin0 = min(old_origin, new_origin)
                    following[new_x] = (origin0,
                        (old << ((old_origin-origin0)*field_bits))
                        + (polynomial << ((new_origin-origin0)*field_bits)))
        rows = following
        stages.append({"stage": stage, "original_bit": index,
                       "remaining_x_maximum": remaining_x,
                       "retained_x_rows": len(rows),
                       "packed_coefficient_bytes": sum((p.bit_length()+7)//8 for _, p in rows.values())})
    output = []
    for x, (origin, polynomial) in sorted(rows.items()):
        count_fields = (polynomial.bit_length()+field_bits-1)//field_bits
        raw = polynomial.to_bytes(count_fields*field_bytes, "little")
        total = 0
        for i in range(count_fields):
            count = int.from_bytes(raw[i*field_bytes:(i+1)*field_bytes], "little")
            if count:
                y = origin+i
                d, e = d0+4*x, e0+15*y-4*x
                assert minimum_d <= d <= maximum_d
                output.append([d, e, count])
                total += count
        # B=1 modulo B-1; the total is <B-1, so this is exact, not
        # merely a modular checksum. The field width exceeds bits.
        assert total == polynomial % field_mask
    return {"baseline": list(baseline), "increments": [list(v) for v in increments],
            "band": [minimum_d, maximum_d], "boolean_variables": bits,
            "field_bits": field_bits, "shifted_baseline": [d0, e0],
            "ordered_vectors": [list(v) for v in vectors], "stages": stages,
            "support_size": len(output), "word_multiplicity": sum(r[2] for r in output),
            "rows": output}
