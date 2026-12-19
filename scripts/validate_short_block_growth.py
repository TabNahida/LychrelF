"""Independently replay complete local growth inequalities and tight walks."""

from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


def reverse(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base*result+digit
    return result


def step(base, width, state, carry):
    x, y = state
    bottom, top = x+reverse(y, base, width), y+reverse(x, base, width)+carry
    delta = int(top >= base**width)
    return (bottom % base**width, top//base if delta else top), delta


def main():
    source = ROOT/"results/short_block_growth.json.gz"
    with gzip.open(source, "rt", encoding="utf-8") as stream:
        data = json.load(stream)
    inequalities, witness_steps, rows = 0, 0, []
    for row in data["rows"]:
        base, width = row["base"], row["local_width"]
        states = [(x, y) for x in range(base**width) for y in range(base**(width-1), base**width)]
        indexes = {state: i for i, state in enumerate(states)}
        assert len(states) == row["vertices"] and 2*len(states) == row["edges"]
        for name, bound in (("lower_certificate", "lower_mean"), ("upper_certificate", "upper_mean")):
            certificate, rate = row[name], Fraction(row[bound])
            a, c = certificate["growth_coefficient"], certificate["step_coefficient"]
            assert Fraction(-c, a) == rate
            assert (a > 0) == (name == "lower_certificate")
            potential = certificate["potentials"]
            assert len(potential) == len(states)
            assert max(potential)-min(potential) == certificate["potential_span"]
            for index, state in enumerate(states):
                for carry in (0, 1):
                    target, delta = step(base, width, state, carry)
                    assert a*delta+c+potential[index]-potential[indexes[target]] >= 0
                    inequalities += 1
            witness = freeze(certificate["tight_witness"])
            assert witness and all(edge[1] == witness[(i+1) % len(witness)][0] for i, edge in enumerate(witness))
            for start, target, delta, carry in witness:
                assert step(base, width, start, carry) == (target, delta)
                witness_steps += 1
            assert Fraction(sum(e[2] for e in witness), len(witness)) == rate
        rows.append({"base": base, "local_width": width,
                     "lower_mean": row["lower_mean"], "upper_mean": row["upper_mean"]})
    bulk_steps = 0
    for failure in data["failed_scalar_component_tests"]:
        base = failure["base"]
        for name, delta in (("zero_overflow_cycle", 0), ("all_overflow_cycle", 1)):
            cycle = freeze(failure[name])
            assert cycle and all(e[1] == cycle[(i+1) % len(cycle)][0] for i, e in enumerate(cycle))
            for start, target, overflow, outside in cycle:
                assert overflow == delta and any(len(set(word)) > 1 for word in start)
                sums = tuple(a+b for a, b in zip(*start))
                c, low = outside[0], []
                for total in sums:
                    c, digit = divmod(total+c, base)
                    low.append(digit)
                assert c == outside[0]
                d, high = outside[1], [0]*3
                for index in (2, 1, 0):
                    d, high[index] = divmod(sums[index]+d, base)
                assert d == outside[1]
                high = high if not delta else high[-1:]+high[:-1]
                assert target == (tuple(low), tuple(high))
                bulk_steps += 1
    result = {"status": "independent_short_block_growth_audit_passed",
              "source_sha256": sha256(source.read_bytes()).hexdigest(),
              "imports_package_implementation": False, "rows": rows,
              "complete_local_potential_inequalities": inequalities,
              "tight_exterior_witness_steps": witness_steps,
              "bulk_scalar_failure_witness_steps": bulk_steps,
              "scope": "Complete finite-block inequalities and matching witness means; no claim that a witness is a realizable infinite numeral trajectory."}
    (ROOT/"results/short_block_growth_validation.json").write_text(
        json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
