"""Focused independent controls for the all-width binary exterior return.

No owner arithmetic or validator is imported. The all-width proof and its
recurrence quantifiers are independently reviewed in the companion note.
"""

from fractions import Fraction as F
from hashlib import sha256
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def reverse(n, width):
    result = 0
    for _ in range(width):
        n, bit = divmod(n, 2)
        result = 2*result+bit
    assert n == 0
    return result


def radial(n):
    result, weight = F(0), F(1, 2)
    while n:
        n, bit = divmod(n, 2)
        result += bit*weight
        weight /= 2
    return result


def shadow(state):
    x, z = state
    total = radial(x)+radial(z)
    overflow = int(total >= 1)
    fraction = total/2**overflow
    width = fraction.denominator.bit_length()-1
    assert fraction.denominator == 2**width and F(1, 2) <= fraction < 1
    return (x+z, reverse(fraction.numerator, width)), overflow


def project(state, width):
    x, z = state
    return x % 2**width, reverse(z % 2**width, width)


def local(state, width, carry):
    low, high = state
    assert 0 <= low < 2**width and 2**(width-1) <= high < 2**width
    assert carry in (0, 1)
    total = high+reverse(low, width)+carry
    overflow = int(total >= 2**width)
    return ((low+reverse(high, width)) % 2**width, total//2**overflow), overflow


def check_projection_controls():
    count, carries = 0, set()
    for width in (1, 2, 7, 13, 33):
        lows = (0, 6, 2**(width+5)-1, 2**(2*width+3)+3*2**(width+1)+6)
        highs = (1, 3, 2**(width+4)-3, 2**(3*width+1)+5)
        for x in lows:
            for z in highs:
                carry = int(radial(x >> width)+radial(z >> width) >= 1)
                target, overflow = shadow((x, z))
                assert local(project((x, z), width), width, carry) == (project(target, width), overflow)
                carries.add(carry)
                count += 1
    assert carries == {0, 1}
    # This exact threshold case refutes replacing the selected tail carry by zero.
    source, width = (6, 5), 2
    target, overflow = shadow(source)
    assert overflow == 1
    assert local(project(source, width), width, 1) == (project(target, width), 1)
    assert local(project(source, width), width, 0)[1] == 0
    return {"widths": [1, 2, 7, 13, 33], "selected_cases": count,
            "both_tail_carries_checked": True,
            "zero_carry_negative_control": {"width": 2, "shadow_source": [6, 5],
                                             "selected_carry": 1, "overflows_by_carry": [0, 1]}}


def check_one_bit_projection():
    count = 0
    for width in (2, 3, 8, 17):
        b = 2**width
        for low in sorted({0, 1, b-2, b-1, min(b-1, b//2+3)}):
            for high in sorted({b//2, b//2+1, b-1}):
                for carry in (0, 1):
                    induced = ((low >> (width-1))+(high & 1)+carry)//2
                    target, overflow = local((low, high), width, carry)
                    narrow = low % (b//2), high//2
                    projected = target[0] % (b//2), target[1]//2
                    assert local(narrow, width-1, induced) == (projected, overflow)
                    count += 1
    return {"widths": [2, 3, 8, 17], "selected_step_cases": count,
            "induced_carry": "floor((inner_low_bit+inner_high_bit+carry)/2)"}


def check_selected_returns():
    records = []
    for width in (7, 8, 33, 65, 129):
        b = 2**width
        for loops in (2, 5):
            full, state = (6, 3), (6, 3*b//4)
            overflows, carries = [], []
            for _ in range(4*width-8):
                carry = int(radial(full[0] >> width)+radial(full[1] >> width) >= 1)
                full, overflow = shadow(full)
                state, actual = local(state, width, carry)
                assert overflow == actual and project(full, width) == state
                overflows.append(overflow)
                carries.append(carry)
            assert full == (b*(6*b-3), 6*b-3)
            assert state == (0, 3*b//4-1)
            for pair in [(1, 0)]*loops+[(1, 1), (0, 0)]:
                for carry in pair:
                    state, overflow = local(state, width, carry)
                    overflows.append(overflow)
                    carries.append(carry)
            gap = 2*width-8+loops
            assert state == (6, 3*b//4)
            word = "".join(map(str, overflows))
            assert word == "110111011111"+"01"*gap
            assert len(word) == 4*width-4+2*loops
            records.append({"width": width, "inserted_loops": loops, "gap": gap,
                            "raw_steps": len(word), "carry_zero_count": carries.count(0),
                            "carry_one_count": carries.count(1),
                            "carry_word_sha256": sha256("".join(map(str, carries)).encode()).hexdigest()})
    return {"walks": len(records), "raw_steps": sum(row["raw_steps"] for row in records),
            "records": records}


def check_depth_cycle(payload):
    cycle = payload["finite_depth_cycle"]
    vertices = cycle["states"]
    assert cycle["width"] == 19 and cycle["double_gap"] == 7
    assert vertices[0] == vertices[-1] == [0, 0, 16134, 394224]
    radial_high = reverse(vertices[0][3], 19)
    assert radial_high == 32259
    assert vertices[0][2]-6 == 63*2**8 and radial_high-3 == 63*2**9
    word = [1, 0, 1, 0, 1, 1]+[0]*7
    assert len(vertices) == 14 and len(cycle["pair_carries"]) == 13
    for source, target, pair, first in zip(vertices, vertices[1:], cycle["pair_carries"], word):
        middle, d0 = local(source[2:], 19, pair[0])
        actual, d1 = local(middle, 19, pair[1])
        assert actual == tuple(target[2:]) and (d0, d1) == (first, 1)
    frozen = json.loads(gzip.decompress((ROOT/"results/binary_three_cluster_product_probe.json.gz").read_bytes()))
    layer = frozen["layers"][-1]
    assert layer["width"] == 19
    retained, edges = set(layer["retained_indices"]), set(map(tuple, layer["edges"]))
    indices = cycle["state_indices"]
    assert all(index in retained for index in indices)
    assert [layer["states"][index] for index in indices] == vertices
    assert all((a, b, label) in edges for a, b, label in zip(indices, indices[1:], word))
    return {"raw_steps_replayed": 26, "retained_vertices_and_edges_verified": True,
            "exact_repeated_depth": 8, "gap": 7,
            "full_bounded_discovery_and_shortest_paths_rerun": False}


def main():
    names = ("results/binary_buffer_return_certificate.json",
             "results/binary_buffer_return_validation.json",
             "results/binary_zero_buffer_review.json")
    bindings = {}
    records = {}
    for name in names:
        payload = json.loads((ROOT/name).read_text())
        records[name] = payload
        for source, expected in payload["source_sha256"].items():
            assert sha256((ROOT/source).read_bytes()).hexdigest() == expected, source
            bindings[source] = expected
        bindings[name] = sha256((ROOT/name).read_bytes()).hexdigest()
    payload = records[names[0]]
    assert records[names[1]]["status"] == "independent_binary_buffer_return_validation_passed"
    result = {"schema": 1, "status": "independent_binary_buffer_return_review_passed",
              "conceptual_findings": "No defect found in the all-width local construction or its stated quantifier limits.",
              "projection": check_projection_controls(),
              "one_bit_lift_projection": check_one_bit_projection(),
              "selected_returns": check_selected_returns(),
              "depth_cycle": check_depth_cycle(payload),
              "scope": "All-width nonemptiness for arbitrary-gap independent-carry exterior graphs only; no actual integer trajectory, recurrent infinite lift, fixed-gap survival, or Lychrel existence follows."}
    for name in ("docs/binary-buffer-return-review.md", "scripts/review_binary_buffer_return.py"):
        bindings[name] = sha256((ROOT/name).read_bytes()).hexdigest()
    result["source_sha256"] = dict(sorted(bindings.items()))
    path = ROOT/"results/binary_buffer_return_review.json"
    path.write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "bound_files": len(bindings),
                      "selected_return_walks": result["selected_returns"]["walks"], "output": str(path)}))


if __name__ == "__main__":
    main()
