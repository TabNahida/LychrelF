# Exact obstructions from the two outermost layers

Here are finite congruence obstructions with no asymptotic
exception in their stated domains. They follow from two layers
at the exterior. A short return can always be extended to two
layers by its stable padding loop.

## 1. An extra modulus at growth one

Write n=b-1, L=2^(p-1), D=L-1 and B=2L-1 for a one-constant-run
return of period p>=3 with exactly one overflow.

**Theorem.** If B divides n, then the least nonnegative remainder
of n modulo D is in **1 through L/2**.

For instance, when B is prime the [middle and digit-sum tests](one-overflow-congruence.md)
force n=B^2 k. Since B=1 modulo D, the following conditions hold
at every width in the indicated schedules.

| Period | Base | Required k modulo D |
| ---: | --- | --- |
| 3 | 49 k+1 | 1 or 2 modulo 3 |
| 5 | 961 k+1 | 1 through 8 modulo 15 |
| 7 | 16129 k+1 | 1 through 32 modulo 63 |

These moduli are coprime to B and to L. In particular, at period
three the [earlier table modulo 28](one-overflow-congruence.md)
can be intersected with 3 not dividing k. The class counts there
do not imply uniform distribution of the actual hits.

**Proof.** Use the [inward notation](two-sided-density.md#1-beginning-at-the-exterior)
and the [no-unequal-carry theorem](one-overflow-congruence.md#2-the-exceptional-carries-cannot-occur-when-b-divides-n).
The first cut has t_1=0 and D U_1+h_1=n. At all cuts 0<=U<=n,
since the overflow sum is U+n C and its deferred offset is U-C.
The second layer satisfies

    D U_2+h_2 = n(2h_1+C_2) - L U_1 + 2h_1.

If h_1=0 the right side is at most n-Ln/D<0. If h_1>=L/2+1
it is at least n(L+2-L/D)>n(D+1). This exceeds D(n+1), since
n>=B>D. Both contradict the left side. Hence 1<=h_1<=L/2<D,
giving the claimed remainder.

There is also an unconditional version for sufficiently large n
at any fixed p. At the first symbol in the [inward sieve](two-sided-density.md)
the permitted r range from 2 to D+1, so floor(r/2) ranges from
1 to L/2. That argument has a size guard and does not need B
dividing n.

## 2. A simultaneous obstruction with several overflows

Let g>=2 and group the schedule into s_i>=1 ordinary rows followed
by an overflow. Suppose p>2g. Write l_i=2^s_i, L=product_i l_i,
D=L-1. The following obstruction needs neither a coprimality
condition nor a large-base limit.

**Theorem.** If **D divides n** then no such schedule can occur.

More generally solve the simultaneous real equations

    l_i z_i = n+z_(i+1),           i modulo g.

If the z_i are all integral, a necessary condition is

    z_(i+1)<=l_i     for every i.                                 (1)

In any such remaining case every overflow at the second layer
must have unequal outgoing carries, with outgoing high bit zero
and low bit one.

Use the matrices R,Q,J of the [matrix sieve](multiple-overflow-density.md#1-matrices-for-one-schedule).
Then z=n Q^(-1) 1=n J 1/D has 0<z_i<n. When D divides n all
coordinates are integers and z_(i+1)>=1+l_i since g>=2.
Thus (1) proves the theorem. For arbitrary n, integrality can
be checked on a single coordinate by the cyclic equations.

### Proof of (1)

At the first cut all ordinary low bits are zero. All overflow
low bits are one and Q U+hat h=n 1 by the exterior equations.
Since 0<=hat h<=Q 1 componentwise, the integral vector

    z-U=Q^(-1) hat h

lies between zero and one. Every entry of Q^(-1) is strictly
positive. If hat h is neither zero nor Q 1 then **every**
component of this vector is strictly between zero and one,
impossible. This leaves two extremal cases.

**All ordinary high bits one.** Then U=z-1. At group i of the
second layer the high starting digit is at most z_i-1, and
the input sum is at least n because the high carry out is one.
If an ordinary input sum equals n, the incoming low bit zero
and the required outgoing high bit one give the output digits
n and zero. The sum stays n through the rest of the group.
The overflow then sends a zero low digit into the next group,
whose high digit is below n. This contradicts its first high bit.

Choose a group with l_i>=4. Its starting sum is now strictly
above n and at most n+z_i-1. Both outgoing carries are one, so
the next sum is at most 2z_i-3<n because z_i=(n+z_(i+1))/l_i<n/2.
There is a second ordinary step and its high bit cannot be one.
This rules out the case.

**All ordinary high bits zero.** Then U=z. Write x_i for the
low starting digit and f_i for the outgoing high carry at
the overflow of group i in the second layer. The starting
high digit of group i is z_i-1+f_(i-1). Every ordinary outgoing
low carry is zero since the incoming low and outgoing high
bits vanish. If the group starts with sum at least z_i,
its overflow sum is at least n+z_(i+1). This forces f_i=1
and gives the next low digit at least z_(i+1). In particular
the next starting sum is again at least z_(i+1). Going round
the cycle would force all f to be one. Then the same calculation
gives x_(i+1)>=l_i x_i+z_(i+1) everywhere, impossible.

Thus every starting sum is strictly below z_i. Necessarily
x_i=0 and f_(i-1)=0 everywhere. For a zero arriving low digit
the preceding overflow sum must be n since its incoming low
bit is one. Hence all its outgoing low bits are one. The
ordinary high inputs in group i, packed into an integer H_i,
must satisfy

    n=l_i(z_i-1)+H_i,      H_i=l_i-z_(i+1).

This gives (1) and the asserted unequal carries.

## 3. Removing the gap restriction

**Theorem.** For any g>=2 and p>2g, a return of period p and
growth g with a growing constant middle is impossible whenever

    2^(p-g)-1 divides b-1.

This includes every placement of the overflows and arbitrary
finite widths. The strict inequality matters. At period four
with growth two the [base-76,501 return](period-four.md) has
3 dividing n=76,500.

### Reduction to two schedules

Set m=p-g>g, L=2^m, n=t(L-1) with t>=1. Section 2 applies
unless there are consecutive overflows, including across the
cyclic seam. Use the [endpoint sum transitions](universal-exterior-growth.md#2-reduce-the-endpoint-equations-to-their-sum).
The first overflow produces a sum at most b. For another
overflow this must be n or b. From n the next overflow gives
b and then there is a forced overflow to 1. From b a single
overflow gives 1. Rotate to start at 1.

It takes at least m-1 ordinary rows to reach a sum that can
overflow, since j such steps give at most 2^(j+1)-1. With
exactly m-1 before the first overflow we would have t=1
and sum n. The forced pair n to b to 1 would leave one
ordinary row, too few for another return to 1. Therefore
there are m ordinary rows together, followed by all g
overflows. The final ordinary output sum lies between L and
2L-1, ruling out t>=3.

* For t=2 only the input n can start at least two overflows
  and close at 1. Thus g=2 and the sums are n, b, 1.
* For t=1 the input is at least b. Its output must be n for
  a further overflow, so the input is 2n. Thus g=3 and the
  sums are 2n, n, b, 1.

In both cases the sum after the ordinary rows is 2L-2. The
high input bits along those rows are therefore exactly the
m bits of L-2, most significant first. This determines the
entire first cut.

### An affine certificate for all m>=7

Here are the details needed to check the bounded calculation
in [adjacent_overflows.py](../scripts/adjacent_overflows.py).
A cut has packed ordinary low and high bits a,h and one pair
(c,z) per overflow. Use the [deferred equations](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths).
The first cut has (a,h)=(0,L-2), then pairs (0,-1),(1,0),
preceded by (1,n-1) for t=1 only. With q the current sum,
the next sum is x+y. On ordinary rows use bits a_i,h_i from
the cut and A_i,H_i from the deeper cut. On overflows choose
the high bit f and store (C,Z) at the deeper cut.

    ordinary     x=q+a_i-b A_i,    y=q+H_i-b h_i
    overflow     x=q+c-b C,        y=z+f,            Z=q-b f

Require both digits in [0,n], Z in [-1,n] and final sum equal
to initial sum. Complementing digits by n, flipping all bits,
and sending z to n-1-z preserves this relation. Use this
symmetry when needed to give h a long zero prefix.

In all generated cuts the two ordinary bit strings consist
of a homogeneous prefix and a suffix of r<=6 bits each, with
the same r for the two strings. The program verifies this at
every step from the affine coefficients. Write P=2^r and let
alpha be the repeated low bit. Each choice of high overflow
bits f is examined. The suffix and overflow rows are always
replayed individually. There are two possible prefix behaviors.

1. **Equal outputs throughout the prefix.** Both outgoing bits
   there are zero. Guess the integer A<P made of all the new
   low bits, and the number k of new low ones at overflows.
   Summing the equations over the cycle, with doubling on
   ordinary rows, gives

       (L-1) q_0 + H = b(A+h+k) - a - sum(c+z+f) = u L+v.

   Here H is the m-bit integer of new high bits. For every
   guess the calculation checks that u is integral and
   |u+v|<127. Since 0<=H<=L-1 and L>=128, q_0 can only be u
   or u-1. This determines H and its suffix T=H modulo P.
   The sum entering the suffix is

       q_* = (L(q_0+alpha)+H-T)/P-alpha.

   Indeed each prefix step sends q to 2q+alpha+H_i. A sum
   q_*<=2n with nonnegative q_0 ensures both digits stayed
   in range along these nondecreasing steps. The replay
   checks closure and the guessed low bits and count.

2. **Unequal outputs in the prefix.** This requires alpha=1
   and sum n, with A_i=1,H_i=0. The sum remains n through
   the rest of the prefix. Guess T, start the suffix at n
   and replay to obtain q_0. If the first unequal output
   follows j equal rows, then

       n+1 = 2^j(q_0+1)+V,

   where V is the first j bits of H. Reducing modulo 2^j
   gives V=(t-1)(2^j-1) since t is one or two. Thus
   K=(q_0+t)/t=L/2^j must be a power of two in [2P,L].
   Conversely each such solution gives the prefix and its
   first unequal output. If the new low suffix is A', the
   full new low and high integers are K-P+A' and
   (t-1)(L-K)+T.

All signs are decided on the entire half-line L>=128 by the
slope and value at 128. The intermediate divisions by P are
exact at powers of two by the choice of T. For a constant
K the power test is direct. The only other slopes occurring
at the test are 1 and 1/2. For K=cL+v with either slope,
the program checks |v|<128c/2, so a power is possible only
at v=0. Unrecognized forms, uncertain signs and incomplete
frontiers stop the certificate with an error.

Starting with the first cut, the successive numbers of
distinct cuts are

| t | Frontier sizes |
| ---: | --- |
| 1 | 1, 1, 5, 7, 2, 0 |
| 2 | 1, 1, 2, 4, 1, 2, 4, 0 |

The small remaining m<7 are exhausted by literal column
enumeration. An accepting cut could be continued indefinitely
by the stable middle. Exhaustion therefore rules out every
finite width and finishes the theorem.

## 4. Checks

The [verification script](../scripts/verify_outer_residues.py)
tests the growth-one condition in all 166 catalogue entries
where B divides n. Among the period-three entries the two
allowed remainders occur 74 times each. It tests 70 cases
with integral z by literal column equations. Eight permit a
second layer, demonstrating the need to retain exceptional
cases when D does not divide n. For consecutive overflows it
exhausts every small case and compares **every cut** of the
affine certificate with a separate chronological column
enumerator for m=7,8,9,10,12. The [report](../results/outer_residues.json)
includes the coefficient pairs and the finite controls.

```sh
python3 -B scripts/verify_outer_residues.py
```
