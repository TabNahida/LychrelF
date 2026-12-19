"""Exact affine support with changing prefix-lattice bit spacing.

The payload cap applies to one packed frontier, not total process memory.
Conditioning Boolean input bits partitions assignments; resulting supports
can overlap and must be merged with OR rather than counted additively.
"""

from functools import lru_cache
from math import gcd


class PayloadCapExceeded(MemoryError):
    """A failed route with complete earlier-stage resource measurements."""

    def __init__(self, stage, attempted_payload, stages):
        super().__init__("exact support frontier exceeds the packed payload cap")
        self.evidence = {"complete": False, "failed_stage": stage,
                         "attempted_partial_payload_bytes": attempted_payload,
                         "complete_stages": stages}


@lru_cache(None)
def _hex_expansion(factor):
    return str.maketrans({format(n, "x"): format(sum(((n >> j) & 1) << (factor*j)
                                                      for j in range(4)), f"0{factor}x")
                         for n in range(16)})


def expand_bits(bits, factor):
    """Map each occupied bit j to factor*j, without filling any holes."""
    if type(bits) is not int or bits < 0 or type(factor) is not int or factor < 1:
        raise ValueError("nonnegative integer bits and positive integer factor required")
    if factor == 1 or not bits:
        return bits
    return int(format(bits, "x").translate(_hex_expansion(factor)), 16)


def prefix_lattice_support(baseline, increments, minimum_d, maximum_d, *,
                           fixed=None, order="dyadic", compress=True,
                           byte_cap=32*1024**2):
    """Return exact fibres (d, minimum_e, y_stride, bits) in a closed band.

    Bit j denotes e=minimum_e+15*y_stride*j. Prefix compression divides
    all processed y coordinates by their gcd. When that gcd decreases,
    bit expansion embeds the previous support into the finer lattice.
    """
    baseline, increments = tuple(baseline), tuple(tuple(v) for v in increments)
    if len(baseline) != 4 or any(type(v) is not int for v in baseline):
        raise ValueError("an integer canonical baseline is required")
    if any(len(v) != 2 or any(type(x) is not int for x in v)
           or v[0] % 4 or sum(v) % 15 for v in increments):
        raise ValueError("increments must belong to the index-sixty lattice")
    if any(type(v) is not int for v in (minimum_d, maximum_d, byte_cap)):
        raise ValueError("integer band endpoints and cap required")
    if minimum_d > maximum_d or byte_cap < 1:
        raise ValueError("ordered band and positive payload cap required")
    fixed = {} if fixed is None else dict(fixed)
    if any(type(i) is not int or not 0 <= i < len(increments)
           or type(value) is not int or value not in (0, 1) for i, value in fixed.items()):
        raise ValueError("fixed choices must name distinct valid Boolean input bits")
    d0, e0 = baseline[2:]
    vectors = []
    for index, (u, v) in enumerate(increments):
        if index in fixed:
            d0, e0 = d0+fixed[index]*u, e0+fixed[index]*v
            continue
        complemented = u < 0
        if complemented:
            d0, e0, u, v = d0+u, e0+v, -u, -v
        vectors.append((u//4, (u+v)//15, index, complemented))
    if order == "dyadic":
        vectors.sort(key=lambda row: (-((abs(row[0]) | abs(row[1]))
                                       & -(abs(row[0]) | abs(row[1]))), -row[2]))
    elif order == "descending_x":
        vectors.sort(key=lambda row: (-row[0], -abs(row[1]), row[2]))
    elif order == "reverse":
        vectors.reverse()
    else:
        raise ValueError("unknown vector ordering")
    lower_x, upper_x = -((d0-minimum_d)//4), (maximum_d-d0)//4
    remaining = sum(row[0] for row in vectors)
    rows = {0: (0, 1)} if lower_x <= remaining and upper_x >= 0 else {}
    initial_payload = len(rows)
    step, stages = 0 if compress else 1, []
    for stage, (dx, dy, original, complemented) in enumerate(vectors, 1):
        following, payload = {}, 0
        remaining -= dx
        lower = max(0, lower_x-remaining)
        next_step = gcd(step, abs(dy)) if compress else 1
        factor = step//next_step if step else 1
        delta = dy//next_step if next_step else 0
        for x, (origin, bits) in rows.items():
            origin *= factor
            bits = expand_bits(bits, factor)
            for xx, yy in ((x, origin), (x+dx, origin+delta)):
                if not lower <= xx <= upper_x:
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
                    raise PayloadCapExceeded(stage, payload, stages)
                following[xx] = new_origin, new_bits
        rows, step = following, next_step
        stages.append({"stage": stage, "original_bit": original,
                       "remaining_x_maximum": remaining, "retained_x_rows": len(rows),
                       "lattice_step": step, "bit_expansion_factor": factor,
                       "packed_support_bytes": payload})
    stride = step or 1
    result = [[d0+4*x, e0+15*stride*origin-4*x, stride, bits]
              for x, (origin, bits) in sorted(rows.items())]
    return {"complete": True, "rows": result,
            "support_size": sum(bits.bit_count() for _, _, _, bits in result),
            "shifted_baseline": [d0, e0], "fixed_bits": [[i, v] for i, v in sorted(fixed.items())],
            "ordered_vectors": [list(v) for v in vectors], "order": order,
            "prefix_lattice_compression": compress, "stages": stages,
            "packed_payload_cap_bytes": byte_cap,
            "peak_packed_frontier_bytes": max([initial_payload, *[row["packed_support_bytes"] for row in stages]])}


def merge_canonical_rows(accumulator, rows, *, byte_cap=32*1024**2):
    """Union compressed fibres into canonical stride-one rows in place."""
    payload = sum((bits.bit_length()+7)//8 for _, bits in accumulator.values())
    for d, e, stride, bits in rows:
        bits = expand_bits(bits, stride)
        if d in accumulator:
            old_e, old_bits = accumulator[d]
            origin = min(e, old_e)
            assert (old_e-e) % 15 == 0
            bits = (bits << ((e-origin)//15)) | (old_bits << ((old_e-origin)//15))
            payload -= (old_bits.bit_length()+7)//8
            e = origin
        payload += (bits.bit_length()+7)//8
        if payload > byte_cap:
            raise MemoryError("canonical output union exceeds its packed payload cap")
        accumulator[d] = e, bits
    return payload
