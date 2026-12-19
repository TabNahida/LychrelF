"""Independent finite controls for the arbitrary single-extra schedule proof.

All local states and free carries are enumerated directly. No schedule
lifting implementation, certificate producer, or SCC helper is imported.
These finite controls audit the analytic proof, not replace its induction.
"""

from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def local_system(width):
    bound = 1 << width
    reverse = [sum(((x >> i) & 1) << (width-1-i) for i in range(width)) for x in range(bound)]

    def transition(x, y, carry):
        high = y+reverse[x]+carry
        overflow = int(high >= bound)
        return ((x+reverse[y]) % bound, high >> overflow, overflow)

    return bound, reverse, transition


def relation(width, schedule):
    bound, _, transition = local_system(width)
    states = {(x, y) for x in range(0, bound, 2) for y in range(bound//2, bound)}
    result = {}
    for source in states:
        image = {source}
        for overflow in schedule:
            image = {target[:2] for x, y in image for carry in (0, 1)
                     for target in [transition(x, y, carry)] if target[2] == overflow}
        assert image <= states
        result[source] = image
    return result


def compose(first, second):
    return {source: {target for middle in image for target in second[middle]}
            for source, image in first.items()}


def cyclic_vertices(graph):
    # Independent reachability test for each vertex; tiny seed graphs suffice.
    result = []
    for source in sorted(graph):
        reached, pending = set(), list(graph[source])
        while pending:
            target = pending.pop()
            if target == source:
                result.append(source)
                break
            if target not in reached:
                reached.add(target)
                pending.extend(graph[target]-reached)
    return result


def seed_controls():
    alternating = relation(3, (0, 1))
    pulse = relation(3, (1, 1))
    square = compose(alternating, alternating)
    cube = compose(square, alternating)
    assert compose(cube, alternating) == cube
    assert cyclic_vertices(compose(pulse, square)) == [(2, 5)]
    assert cyclic_vertices(compose(pulse, cube)) == [(2, 5)]
    assert not cyclic_vertices(pulse)
    k1 = relation(7, (1, 1, 0, 1))
    assert not cyclic_vertices(k1)
    return {"width_three_states": len(alternating), "A_four_equals_A_three": True,
            "k_two_pulse_cycles": [[2, 5]], "k_at_least_three_pulse_cycles": [[2, 5]],
            "k_zero_empty_width": 3, "k_one_empty_width": 7,
            "k_one_states": len(k1), "k_one_edges": sum(map(len, k1.values()))}


def inverse_controls():
    rows = []
    for width in range(4, 10):
        bound, reverse, transition = local_system(width)
        minimum = 2*bound
        targets = {((1+a)*bound//2-6, 3*bound//4-2+z): (a, z)
                   for a in (0, 1) for z in (0, 1)}
        predecessors = {target: set() for target in targets}
        for x in range(bound):
            for y in range(bound//2, bound):
                for carry in (0, 1):
                    u, v, overflow = transition(x, y, carry)
                    if x % 2:
                        assert overflow == 1
                        minimum = min(minimum, v+reverse[u])
                    elif overflow == 0:
                        for next_carry in (0, 1):
                            p, q, second_overflow = transition(u, v, next_carry)
                            if second_overflow == 1 and (p, q) in targets:
                                predecessors[(p, q)].add((x, y))
        assert minimum == 3*bound//4-1
        details = []
        for target, extension in targets.items():
            values = sorted({y+reverse[x] for x, y in predecessors[target]})
            expected = 3*bound//4-(1 if extension == (1, 1) else 2)
            assert values == [expected]
            details.append({"extension": extension, "predecessors": len(predecessors[target]),
                            "H_values": values})
        rows.append({"width": width, "minimum_post_compulsory_H": minimum,
                     "inverse_01_targets": details})
    return rows


def main():
    controls = {"seeds": seed_controls(), "inverse_01": inverse_controls()}
    sources = ["scripts/review_binary_single_extra_overflow.py",
               "docs/binary-single-extra-overflow.md",
               "docs/binary-single-extra-overflow-review.md",
               "results/binary_single_extra_overflow.json"]
    result = {"status": "independent_single_extra_scalar_controls_passed",
              "scope": "Complete finite local relations and all scalar states through width nine. The arbitrary-width and arbitrary-period proof is analytic.",
              "conceptual_review": "docs/binary-single-extra-overflow-review.md",
              "correctness_defects_found": [],
              "controls": controls,
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}}
    (ROOT/"results/binary_single_extra_overflow_review.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "inverse_widths": len(controls["inverse_01"]),
                      "seeds": controls["seeds"]}))


if __name__ == "__main__":
    main()
