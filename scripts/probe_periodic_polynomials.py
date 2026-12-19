"""Reproducible first search with rational periodic polynomial blocks."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.periodic_polynomial_orbits import explore_periodic_polynomial
from lychrelf.polynomial_orbits import explore_polynomial_orbit


def template(base, width, leading, left, middle, right, trailing):
    """Coefficients of u (left-word)^k v (right-word)^k z, high first."""
    B=base**width
    a,c=F(left,B-1),F(right,B-1)
    # Append the first repeat, one middle digit, the second repeat, and
    # one trailing digit. Every operation is a polynomial concatenation.
    return ((leading+a)*base**2,
            (middle-base*a+c)*base,
            trailing-base*c)


def evaluate(coefficients,q):
    result=F(0)
    for value in coefficients:
        result=result*q+F(value)
    assert result.denominator==1
    return int(result)


def reverse(value,base):
    result=0
    while value:
        value,digit=divmod(value,base)
        result=result*base+digit
    return result


def main():
    rows,certificates,summaries=[],[],[]
    comparisons=0
    for base in (3,4,6,10,14):
        for width in (1,2):
            B=base**width
            words=range(B) if width==1 else sorted({0,1,base,base+1,B-2,B-1})
            fixed=sorted({0,1,base-2,base-1})
            counts=Counter()
            seen=set()
            for leading,left,middle,right,trailing in product((1,base-1),words,fixed,words,(0,1)):
                if left in (0,B-1) and right in (0,B-1):
                    continue  # Previously supported extreme-block cases.
                coefficients=template(base,width,leading,left,middle,right,trailing)
                if coefficients in seen:
                    continue
                seen.add(coefficients)
                report=explore_periodic_polynomial(base,coefficients,word_width=width,max_steps=32,min_k=1)
                status=report["status"]
                counts[status]+=1
                row={"base":base,"word_width":width,"coefficients":list(map(str,coefficients)),
                     "template":[leading,left,middle,right,trailing],
                     "status":status,"transitions":report["transitions_derived"],
                     "minimum_original_parameter":report["minimum_original_parameter"]}
                # Independent scalar checks at the common domain for every
                # derived phase, including unclosed paths.
                k=report["minimum_parameter"]
                q=B**k
                for phase in report["phases"]:
                    value=evaluate(phase["coefficients"],q)
                    rev=evaluate(phase["reverse_coefficients"],q)
                    assert value>0 and reverse(value,base)==rev
                    assert value+rev==evaluate(phase["successor_coefficients"],q)
                    comparisons+=1
                if report["cycle"]:
                    row["cycle"]=report["cycle"]
                    # If a cycle phase is integral, ask the older engine
                    # whether it already supports that exact eventual tail.
                    start=report["cycle"]["start_step"]
                    phase=tuple(map(F,report["phases"][start]["coefficients"]))
                    old=None
                    if all(c.denominator==1 for c in phase):
                        old=explore_polynomial_orbit(base,phase,max_steps=64)
                    report["integral_tail_old_engine_status"]=None if old is None else old["status"]
                    if base==4 and phase==(F(320),F(-20),F(0)):
                        report["known_tail_identity"]={
                            "reference":"docs/power-of-two-family.md",
                            "identity":"entry polynomial is A(q)=320*q^2-20*q exactly",
                            "reference_parameter":"word_width*k in the final common parameter",
                            "classification":"predecessor of the known base-four family"}
                    row["certificate_index"]=len(certificates)
                    certificates.append(report)
                rows.append(row)
            summary={"base":base,"word_width":width,"unique_templates":len(seen),"outcomes":dict(counts)}
            summaries.append(summary)
            print(json.dumps(summary),flush=True)
    result={"experiment":"first_periodic_polynomial_probe",
            "proof_document":"docs/periodic-polynomial-orbits.md",
            "max_steps":32,"rows":rows,"summaries":summaries,"certificates":certificates,
            "independent_scalar_phase_checks":comparisons,
            "scope":"Only the stated two-word templates; an unclosed coefficient trace is unresolved and its parameter domain may grow on extension. Integral-tail recovery is not a full known-family classification."}
    (ROOT/"results/periodic_polynomial_probe.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"candidates":len(rows),"certificates":len(certificates),"scalar_checks":comparisons}),flush=True)


if __name__=="__main__":
    main()
