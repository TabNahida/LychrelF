# Counting ordinary Lychrel integers from one growing run

Write L_b(D) for the number of D-digit positive integers avoiding
palindromes under ordinary reverse-and-add, including time zero.

**General lower bound.** Whenever a base b admits a nonpalindromic
one-constant-run identity with fixed ends at each phase,

    L_b(D) = Ω((b+1)^(D/2)).

**Stronger bound at period three.** For every such period-three
identity, without any bound on the base or the width,

    L_b(D) = Ω((1.03 b)^(D/2)).

In particular the exponent for the counting function up to X is
strictly above one half. For a bound with rate R in these formulas
use the longest complete digit length below X to get Ω(X^α) with
α=log(R)/(2 log(b)). All constants may depend on the base and on
the chosen family. Distinct counted integers can merge. See the
[period-three classification](one-run-period-three.md) for a
different question about disjoint orbits.

## 1. A choice at each opposite pair

Pad the fixed ends into a common stable cut of width w on each side.
Choose any phase that will overflow. For all sufficiently large D
the reference has D digits at this phase, since the length of the
middle varies by one with the parameter. Its middle digit d satisfies
0<d<n=b-1 and 2d differs from n. Put

    σ = 1 if 2d<n and -1 otherwise.

Independently replace each opposite pair in the middle by any ordered
pair with sum 2d or 2d+σn. Keep any single center digit. For a sum r
there are min(r+1,2n+1-r) ordered splits. The two counts add to
**n+2=b+1**, independently of d.

Let E have a 1 in both positions of every pair whose sum changed,
zero elsewhere. It is symmetric in width D. The first addition
changes by σ(b-1)E. In low-first order this difference has signed
digits σ(e_(i-1)-e_i), with e_i the digits of E extended by zeros.
They are antisymmetric about the new center in width D+1, have
absolute value at most one and are supported in the enlarged middle.
Its reference digit is again between 1 and b-2. No further carry
or borrow occurs. The next reverse-and-add cancels the entire
difference. Both modified words retain a fixed outer mismatch.
Consequently, for all sufficiently large D,

    L_b(D) >= (b+1)^floor((D-2w)/2).

Any actual one-run family avoiding palindromes has such a fixed
mismatch at every phase. Otherwise the equal-width ends would be
mutual reversals and the middle a palindrome. The same argument
allows earlier starting phases whenever the change can be made to
double exactly until the overflow. The [separate base-13 and base-197
bounds](odd-one-run-counts.md) use this and longer carry transfers.

## 2. An all-base restriction at period three

Use the [period-three notation](one-run-period-three.md). The base is
b=49k+1, n=b-1=7a, a=7k, k>=1. The schedule is 001, starting just
after the overflow, and d_0=ja, 1<=j<=6. We show

    j belongs to {2,3,4,5}.
    k = 2 mod 4 is impossible.
    k = 3 mod 4 requires j=3 or 4.

This argument is independent of the finite base census.

### Inverting one layer

For the inner cut write the two ordinary entries as (C_i,H_i)
for i=0,1. At the overflow write (C_2,Z) and abbreviate U=Z+C_2.
The outer cut has the corresponding lower case carries and
abbreviation U_old=z+c_2. These are the [deferred entries](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths).
The canonical exterior is covered by setting every stored entry
to zero, then requiring h_2=1 and positive leading digits on the
first layer. In particular its U is zero.

Whenever 0<Z<n, the equation x_0=Z+b(h_2-C_2)+c_2 forces
h_2=C_2. Thus the input sum at the overflow and the old U satisfy

    q_2 = U+n C_2,      U_old = q_0-U.

For each ordinary row i=1,0 in descending order, if q_(i+1) differs
from n, the two outward carries h_i and C_i must agree. Otherwise
the two outputs would be 0 and n. Consequently

    q_i = b C_i + floor((q_(i+1)-H_i)/2),
    c_i = (q_(i+1)-H_i) mod 2.

At the next cut outwards the ordinary entries are (c_i,C_i).
The remaining bit c_2 can be tried both ways. A necessary condition
is -1<=U_old<=n+1. All applications below have 0<Z<n and neither
of the two sums used as inputs to the floor formulas equals n.

Complementing all digits and replacing each carry by its opposite
preserves the interior equations. It sends U to n-U and j to 7-j.
Thus it suffices to show that for the excluded j<=3 the entire
predecessor set has 0<U<n. The complementary case then also cannot
contain the exterior. We do not assume that the exterior itself is
invariant under complementation.

### Where the reverse paths stop

In the stable cut U=ja and the three low carries are the three
binary digits of j, most significant first. The first two high
carries agree with their low carries. Inverting the cut leaves all
these data unchanged except possibly the last low bit. This follows
by substitution of q_i=2d_i. Continuing with the unchanged cut
only repeats this choice. Consider the first flipped last bit.

For j=1 that flip forces q_2=a and q_0=floor(a/4), hence
U_old=floor(a/4)-a<-1. This excludes j=1,6.

For j=2,3 both ordinary carry pairs initially have bits 0,1
respectively. The following table gives the next inverse step
from the flip. The two pair columns give the newly obtained
ordinary entries. The last bit at that new cut may be either value.

| k modulo 4 | j | q_2 | q_1 | (c_0,C_0) | (c_1,C_1) | U_old |
| --- | ---: | ---: | ---: | --- | --- | --- |
| 2 | 2 | 9a | 23a/2 | (1,0) | (1,1) | (15a-2)/4 |
| 2 | 3 | 3a | 17a/2 | (1,0) | (1,1) | (5a-2)/4 |
| 3 | 2 | 9a | (23a+1)/2 | (0,0) | (0,1) | (15a+1)/4 |

Write V for the last column. For the first two rows another inverse
step would have t=q_2=V+7a C_2 and

    q_1=b+floor((t-1)/2),        q_0=b+floor(q_1/2).

Thus q_0-V >= 3b/2-3V/4-1 > n+1. For the last row the same formulas
omit both additions of b. Then q_0-V <= (7a-3V)/4 < -1.
All the inequalities use a>=7. This proves the restrictions.

## 3. Odd bases of period three

Here 4 divides k by Section 2. At phase zero allow opposite sums

    2d_0,   2d_0 + σn/4,

where σ is chosen for the phase-two middle digit d_2. Changes at
the next two phases are σn/4 and σn/2 on each affected position.
For j=2, the successive middle fractions before the overflow are
4/7 and 1/7 and σ=1. For j=3 they are 6/7 and 5/7 and σ=-1.
The changed digits are in range. The other two cases follow by
complementation. Thus the difference at the overflow is σnE,
and Section 1 applies. There are (39/28)n+2 choices per pair
for j=2,5 and (41/28)n+2 for j=3,4. Both exceed 1.03b.

## 4. Even bases of period three

Write k=r+4s with r=1 or 3 and s>=0. We construct a 16-state
nonnegative weighted matrix A(s) for the two ordinary additions
from phase zero to phase two. The last pair sum must be one of
the two sums in Section 1 for d_2. The state at a radial cut is
(c_0,h_0,c_1,h_1). For a proposed destination (C_0,H_0,C_1,H_1)
and each allowed q_2, solve backwards for i=1 then i=0,

    2q_i = q_(i+1) - c_i - H_i + b(C_i+h_i),
    x_(i+1) = q_i+c_i-b C_i,
    y_(i+1) = q_i+H_i-b h_i.

Keep only integer solutions with 0<=q_i<=2n and digits in [0,n].
This is a transfer between successive layers, not a time cycle.
The starting and ending vertex S has both carries in each row
equal to the corresponding stable bit of j.

The [verifier](../scripts/verify_one_run_multiplicity.py) uses only
edges valid over the whole progression. The slopes of b and both
possible q_2 are divisible by four, so both parity decisions are
independent of s. Every slack in the inequalities is then affine.
Its value at zero and its first difference must both be nonnegative.
For the two affine expressions q_0+1 and 2b-1-q_0, use the smaller
constant term plus s times the smaller slope as the edge weight.
This never exceeds the available number of ordered digit pairs.

Use m=floor(D/2)-w-2 layers beginning at depth w+1 from each end,
where the outside pair has depth zero. The unused surrounding
middle pairs keep the reference carries on both cuts. A closed
walk at S replaces precisely these layers, giving an admissible
input for Section 1 after two additions. The fixed mismatches
are untouched. No input word is counted twice. Its low carries
are forced by the outer cut and its high carries by the inner cut,
first in row zero, then in row one. Thus L_b(D)>=(A(s)^m)[S,S].

Let v(s)=A(s)^32 e_S. The verifier uses integer polynomial arithmetic
and checks every coefficient of

    100 A(s)v(s) - R b(s)v(s)

is nonnegative. There are 16·34=544 integer comparisons per row
of the table counting each j separately. The constant term of
v_S is positive.

| r | j | R |
| --- | --- | ---: |
| 1 | 2,5 | 123 |
| 1 | 3,4 | 103 |
| 3 | 3,4 | 123 |

By nonnegativity the count is at least v_S (Rb/100)^(m-32) for
m>=32. This proves the claimed bound uniformly in the possible
period-three progressions. All six matrices, their minimum
coefficient margins and the [literal controls](../results/one_run_multiplicity.json)
are retained. The controls include two parity choices for the
middle length, replays from the [whole catalogue](../scripts/one_run_catalog.py)
and corruption tests in the associated test suite. The polynomial
inequalities do not rely on sampling any progression.

```sh
python3 -B scripts/one_run_catalog.py
python3 -B scripts/verify_one_run_multiplicity.py
```
