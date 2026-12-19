# An all-period obstruction for alternating middle digits

**Theorem.** Let b=3a+1 with integer a>=3. In a one-constant-run
return whose middle alternates between a and 2a, the length growth
g in p steps satisfies **2g < p**. The period and the lengths of the
fixed ends are arbitrary. This includes the decimal middle 3,6 and
the base-13 middle 4,8. Other digit cycles need not obey the strict
inequality. For instance the [base-197 examples](base197-one-run.md)
have 2g=p with a different middle.

The proof uses only the two layers immediately outside a stable
middle, together with an endpoint observation.

## 1. Equality requires alternating overflows

At a step of reverse-and-add let s be the sum of the exterior
digits. The [upper potential](universal-exterior-growth.md#4-uniform-upper-potential)
is floor(log2 s) when s<b and 1+floor(log2(s-b+1)) otherwise.
Writing delta for the overflow bit, every edge satisfies

    1-2 delta + P(s)-P(s') >= 0.

Sum around a closed walk. If 2g=p every edge must have zero cost.
An overflow with s=b-1 sends s to b and has cost
floor(log2(b-1))-2 > 0 for b>=9. All remaining overflows send
s>=b to s-b+1<=b-1. Hence two overflows cannot be consecutive.
Exactly half the steps overflow, so their cyclic order is alternating.

## 2. Work from the middle towards the outside

Rotate time to group the steps as ordinary A followed by overflowing
B. The input middle digits at A and B are called u and v respectively.
The same pair repeats in every group. Within one radial layer q_A
and q_B denote sums of opposite digits. The low carry from the
outside is c, the high carry to the outside is h. Capital C,H
are the two carries at the inner cut. Use the [deferred high digit](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths)
z at B. The exact equations are

    x_B = q_A+c_A-b C_A,          y_B = q_A+H_A-b h_A,
    x_A' = q_B+c_B-b C_B,         y_A' = z_B+h_B,
    Z_B = q_B-b h_B.

Here x,y denote low, high digits and A' is the next group.
In particular q_B=x_B+y_B, and q_A is the sum of the digits
produced by the previous group. All digits are between 0 and 3a.

Let e=0 for u=a and e=1 for u=2a, so the stable carries at A,B
are e,1-e. The stable inner cut S has entries

    (C_A,H_A)=(e,e),       (C_B,Z_B)=(1-e,u-(1-e)).

First find **every predecessor** of S. Since 0<Z_B<b-1, the equation
for x_A' forces h_B=C_B, so q_B=2v. At A, having h_A different
from C_A requires q_A=b-1 and digits 0 and b-1 in the two
columns. This would give q_B=b-1, impossible. Hence h_A=C_A=e.
The equation q_B=2q_A+c_A+e-2be forces c_A=e by parity, giving
q_A=2u. Therefore x_A'=u+c_B-(1-e) and y_A'=2u-x_A'.
Every preceding cut has in each group exactly the form

    (c_A,h_A)=(e,e),       (c_B,z_B)=(t,u-t),  t in {0,1}.

All these choices work, independently. The only choice reproducing
S in that group is t=1-e.

## 3. Each changed choice has no predecessor

Try another layer going outward. Take any changed group with t=e.
At every group the B column still has 0<Z_B<b-1 and thus h_B=C_B.
In particular the digit x_A arriving **from the previous group**
lies between u-1 and u+1, regardless of its choice.

* If u=a, the changed inner entry is (0,a), forcing q_B=a.
  The A carries at the inner cut are zero. As before q_B differs
  from b-1, so h_A=0. Then q_A=floor(a/2), smaller than the
  low digit x_A>=a-1 for a>=3.
* If u=2a, the changed entry is (1,2a-1), forcing q_B=5a.
  Now h_A=C_A=H_A=1. Thus q_A=b+floor((5a-1)/2)>5a+1.
  The two digits can sum to at most (2a+1)+3a=5a+1.

Both are impossible. Thus even with arbitrarily many groups,
the only inward path of two or more layers reaching S has S as
its penultimate cut. The outermost layer is also covered by the
equations, with c_A=c_B=0, h_A=0, h_B=1 and z_B=0. That cut is
neither S nor any of its possible predecessors since u-t>=2.
Induction rules out every finite path from the exterior to S.
This proves the theorem without enumerating any period.

## 4. Checks and limits

The [finite controls](../scripts/verify_alternating_obstruction.py)
recompute all predecessor choices for one group from unrestricted
digits. They compare every changed group with both choices of its
previous group in bases 10, 13 and further test bases. The first
inequality need not be strict at a=2, and the tests retain this
exception. A numerical period cutoff is not used in the proof.

This argument says nothing about schedules with slower growth or
about general decimal trajectories. It was prompted by an incomplete
forward search of the decimal period-32 alternating schedule. The
[finite searches](one-run-frontiers.md) address the other schedules.
