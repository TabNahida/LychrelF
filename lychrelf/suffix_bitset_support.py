"""Exact affine support fibres with separate one-dimensional word counts.

Bit j in a returned row (d, e_min, bits) means that (d, e_min+15*j)
occurs. Support does not record its individual Boolean multiplicity.
"""


def column_extrema(baseline, increments):
    """Return every reachable d with its exact minimum and maximum e.

Each extreme is attained by a Boolean assignment. Intermediate e values
need not occur; these intervals are used only as a necessary relaxation.
"""
    d0, e0 = baseline[2:]
    vectors = []
    for u, v in increments:
        if u % 4 or (u+v) % 15:
            raise ValueError("increments must belong to the index-sixty lattice")
        if u < 0:
            d0, e0, u, v = d0+u, e0+v, -u, -v
        vectors.append((u//4, (u+v)//15))
    ranges, stages = {0: (0, 0)}, []
    for dx, dy in vectors:
        following = dict(ranges)
        for x, (low, high) in ranges.items():
            xx, lower, upper = x+dx, low+dy, high+dy
            if xx in following:
                old_low, old_high = following[xx]
                lower, upper = min(lower, old_low), max(upper, old_high)
            following[xx] = (lower, upper)
        ranges = following
        stages.append(len(ranges))
    return {'rows': [[d0+4*x, e0+15*low-4*x, e0+15*high-4*x]
                     for x, (low, high) in sorted(ranges.items())],
            'prefix_reachable_column_counts': stages}


def band_support(baseline, increments, minimum_d, maximum_d, *, byte_cap=32*1024**2):
    """Compute exact support in an inclusive d band using Boolean bitsets.

The cap limits one frontier's packed payload, not Python process memory.
Exceeding it raises MemoryError rather than returning partial support.
"""
    if len(baseline) != 4 or any(type(v) is not int for v in baseline):
        raise ValueError("an integer canonical baseline is required")
    if any(type(v) is not int for v in (minimum_d, maximum_d, byte_cap)):
        raise ValueError("integer band endpoints and payload cap are required")
    if minimum_d > maximum_d or byte_cap < 1:
        raise ValueError("the band must be ordered and the payload cap positive")
    increments = tuple(tuple(v) for v in increments)
    if any(len(v) != 2 or any(type(x) is not int for x in v)
           or v[0] % 4 or sum(v) % 15 for v in increments):
        raise ValueError("increments must belong to the index-sixty lattice")
    d0, e0 = baseline[2:]
    vectors = []
    for index, (u, v) in enumerate(increments):
        complemented = u < 0
        if complemented:
            d0, e0, u, v = d0+u, e0+v, -u, -v
        vectors.append((u//4, (u+v)//15, index, complemented))
    vectors.sort(key=lambda row: (-row[0], -abs(row[1]), row[2]))
    lower_x, upper_x = -((d0-minimum_d)//4), (maximum_d-d0)//4
    remaining = sum(v[0] for v in vectors)
    rows = {0: (0, 1)} if lower_x <= remaining and upper_x >= 0 else {}
    stages = []
    for stage, (dx, dy, index, complemented) in enumerate(vectors, 1):
        remaining -= dx
        lower, upper = max(0, lower_x-remaining), upper_x
        following, payload = {}, 0
        for x, (origin, bits) in rows.items():
            for xx, yy in ((x, origin), (x+dx, origin+dy)):
                if not lower <= xx <= upper:
                    continue
                if xx in following:
                    old_origin, old_bits = following[xx]
                    new_origin = min(old_origin, yy)
                    new_bits = ((old_bits << (old_origin-new_origin))
                                | (bits << (yy-new_origin)))
                    payload -= (old_bits.bit_length()+7)//8
                else:
                    new_origin, new_bits = yy, bits
                payload += (new_bits.bit_length()+7)//8
                if payload > byte_cap:
                    raise MemoryError("exact support frontier exceeds the packed payload cap")
                following[xx] = (new_origin, new_bits)
        rows = following
        stages.append({"stage": stage, "original_bit": index,
                       "remaining_x_maximum": remaining, "retained_x_rows": len(rows),
                       "packed_support_bytes": payload})
    support = [(d0+4*x, e0+15*origin-4*x, bits)
               for x, (origin, bits) in sorted(rows.items())]

    # Independently of y, a full univariate product counts every word.
    # Field width q+1 is enough since each coefficient is at most 2^q.
    field_bits = len(increments)+1
    counts = 1
    for dx, _, _, _ in vectors:
        counts += counts << (field_bits*dx)
    mask = (1 << field_bits)-1
    column_counts = [[d0+4*x, (counts >> (field_bits*x)) & mask]
                     for x in range(max(0, lower_x), min(upper_x, sum(v[0] for v in vectors))+1)]
    column_counts = [row for row in column_counts if row[1]]
    assert {d for d, _, _ in support} == {d for d, _ in column_counts}
    return {"rows": support, "column_word_counts": column_counts,
            "support_size": sum(bits.bit_count() for _, _, bits in support),
            "word_multiplicity": sum(count for _, count in column_counts),
            "shifted_baseline": [d0, e0], "ordered_vectors": [list(v) for v in vectors],
            "stages": stages, "word_count_field_bits": field_bits,
            "word_count_packed_bytes": (counts.bit_length()+7)//8,
            "packed_payload_cap_bytes": byte_cap, "complete": True}


def iter_support(rows):
    """Yield sorted (d,e) pairs without constructing a decoded form table."""
    for d, minimum_e, bits in rows:
        while bits:
            low = bits & -bits
            yield d, minimum_e+15*(low.bit_length()-1)
            bits -= low
