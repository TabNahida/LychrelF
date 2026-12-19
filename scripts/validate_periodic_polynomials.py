"""Independent scalar and coefficient audit of periodic-polynomial certificates."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]


def evaluate(coefficients,q):
    result=F(0)
    for c in coefficients:
        result=result*q+F(c)
    assert result.denominator==1
    return int(result)


def reverse(number,base):
    result=0
    while number:
        number,digit=divmod(number,base)
        result=result*base+digit
    return result


def main():
    source=ROOT/"results/periodic_polynomial_probe.json"
    data=json.loads(source.read_text())
    comparisons=cycles=seeds=0
    seed_records=[]
    for summary in data["summaries"]:
        rows=[row for row in data["rows"] if row["base"]==summary["base"]
              and row["word_width"]==summary["word_width"]]
        assert len(rows)==summary["unique_templates"]
        assert Counter(r["status"] for r in rows)==summary["outcomes"]
    for index,certificate in enumerate(data["certificates"]):
        b=certificate["base"]; B=b**certificate["word_width"]
        origin=certificate["parameter_origin_shift"]
        k=certificate["minimum_parameter"]
        phases=certificate["phases"]; cycle=certificate["cycle"]
        for phase in phases:
            a=tuple(map(F,phase["coefficients"]))
            r=tuple(map(F,phase["reverse_coefficients"]))
            s=tuple(map(F,phase["successor_coefficients"]))
            assert tuple(x+y for x,y in zip(a,r))==s
            for parameter in (k,k+1,k+3):
                q=B**parameter
                value=evaluate(a,q)
                assert value>0
                assert reverse(value,b)==evaluate(r,q)
                assert value!=reverse(value,b)
                comparisons+=1
        start=tuple(map(F,phases[cycle["start_step"]]["coefficients"]))
        end=tuple(map(F,certificate["final_coefficients"]))
        degree=len(start)-1
        assert end==tuple(c*B**(cycle["parameter_growth"]*(degree-i))
                          for i,c in enumerate(start))
        assert start==(F(320),F(-20),F(0)) and b==4
        assert certificate["word_width"]*k>=2
        cycles+=1
        seed=evaluate(certificate["input_coefficients"],B**(origin+k))
        current=seed
        assert current==evaluate(phases[0]["coefficients"],B**k)
        for step in range(cycle["start_step"]+2*cycle["period"]):
            assert current!=reverse(current,b)
            if step==cycle["start_step"]:
                assert current==320*B**(2*k)-20*B**k
            current+=reverse(current,b)
        expected=320*B**(2*(k+2*cycle["parameter_growth"]))-20*B**(k+2*cycle["parameter_growth"])
        assert current==expected
        seeds+=1
        seed_records.append({"certificate_index":index,"seed_decimal":str(seed),
                             "original_parameter":origin+k,
                             "base":b,"verified_prefix_and_cycle_steps":cycle["start_step"]+2*cycle["period"],
                             "proved_future":"Exact entry into the known power-of-two family."})
    report={"status":"independent_periodic_polynomial_certificate_audit_passed",
            "proof_document":"docs/periodic-polynomial-orbits.md",
            "source_sha256":sha256(source.read_bytes()).hexdigest(),
            "candidate_count":len(data["rows"]),"exact_scaled_returns":cycles,
            "scalar_phase_reversals_at_three_parameters":comparisons,
            "certified_seed_entries_checked":seeds,"seed_records":seed_records,
            "scope":"All positive certificates and recorded outcome counts; finite unresolved trajectories are not exclusions."}
    (ROOT/"results/periodic_polynomial_validation.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
