# A second congruence for one digit of growth

**English** · [简体中文](one-overflow-congruence.zh-CN.md) · [Topic index](topics.md)

Consider any period p>=3 with exactly one overflow. Use phase zero
just after it and put

    n=b-1,   L=2^(p-1),   D=L-1,   B=2L-1,
    J=B d/n,

where d is the phase-zero middle digit. The [middle and digit-sum
conditions](one-overflow-census.md#2-why-unbounded-periods-reduce-to-a-finite-search)
require 0<J<B integral and gcd(B,n) dividing d.

**Theorem.** If B divides n, each accepting path satisfies

    L^2 d = B floor(J/2)      modulo gcd(B^2,n).               (1)

There is no width limit. The proof works for unmarked identities
without testing for palindromes. In particular if the reduced middle
denominator is B, then n=B^2 k for some integer k and

    J k = 4 floor(J/2)        modulo B.                        (2)

Thus even J requires k=2 modulo B, and odd J requires
k=2-2/J modulo B, using the inverse of J modulo B. If n=B^2 k
but J is not a unit, (2) still holds. In that case odd J is
impossible and even J requires k=2 modulo B/gcd(B,J).

At period three, b=49k+1. Combining (2) with the independent
[small-modulus restrictions](one-run-multiplicity.md#2-an-all-base-restriction-at-period-three)
leaves just the following classes, for all integer bases.

| J | k modulo 7 | k modulo 28 | Accepting bases through 56,181,149 |
| ---: | ---: | --- | ---: |
| 2 | 2 | 9, 16 | 11 |
| 3 | 6 | 13, 20, 27 | 18 |
| 4 | 2 | 9, 16, 23 | 11 |
| 5 | 3 | 17, 24 | 16 |

These are necessary tests. They do not predict that any particular
candidate accepts.

For the corresponding identity at arbitrary growth, see the
[weighted carry correction](one-run-transport.md). The [integer
search](lifted-one-overflow.md) uses the coordinate in Section 3.

## 1. Exact transport across a layer

Use the [packed notation](one-overflow-density.md#1-one-radial-layer).
The inner cut has ordinary low and high carry integers t,h in [0,D],
earliest bit most significant. The overflow has low bit C, deferred
offset Z and U=Z+C. Primes denote the next cut **outwards**.
At the canonical exterior take all stored values zero and require
an outgoing high carry of one at the overflow. The extra condition
on the positivity of leading digits can only restrict the paths.

Write s=p-1, let q_i be the input sum of the two opposite digits at
phase i, and f the outgoing high carry at the overflow. Put e=f-C.
The two phase-zero digits are q_s+C'-bC and Z'+f. Together with
Z=q_s-bf and the ordinary column equations this gives

    q_s = U+n f+e,
    q_0 = U+U'+(b+1)e,
    L q_0 = q_s-t'-h+b(t+h').

Define two integers at each cut,

    F=L U+t-h,                 G=L F-B h.

Substitution, allowing every neutral sum, gives with R=f-Le+t+h'

    F'-F = -B(U+e) + n R,                                    (3)
    G'-G = -B F + L n R - B(Le+h'-t).                         (4)

Both vanish at the exterior in the sense that F=G=0 there.
In particular F is divisible by M=gcd(B,n) at every reachable
cut. This is valid even when B does not divide n. In that general
case (4) still gives the exact correction to (1),

    G_stable = B sum(Le+h'-t)    modulo gcd(B M,n),            (5)

summing over all layers from the exterior to the stable cut.

## 2. The exceptional carries cannot occur when B divides n

Assume from here on B divides n. Since 2L=B+1, (3) implies

    U+2(t-h) = 0 modulo B.                                    (6)

**Overflow.** If f differs from C then q_s=n. Indeed two additions
of an incoming bit to the same sum can give different outgoing
carries only at that sum. This also follows from the offset and
low-digit bounds. For f=0,C=1 we have Z=n, U=n+1. By (6) and
|t-h|<=D this forces t=D,h=0.

This cut is trapped. At the next step inwards the buffered high
digit at phase zero must be n, since the offset n forces the
exterior high overflow carry to be zero. Now q_0>=n, and the high
ordinary carry out is zero. Thus q_0=n, its incoming high bit is
zero and the incoming low bit is one. The two output digits are
0,n. Repeating at every ordinary row gives q_s=n and the very same
cut t=D,h=0,C=1,Z=n again. It cannot be stable. The other case
f=1,C=0 is its complement. Complement every digit within [0,n]
and reverse each carry bit. This preserves the interior equations
with U mapped to n-U. No complement symmetry of the exterior is
needed. Therefore e=0 on every accepting layer.

**Ordinary phases.** Suppose some t_j differs from h'_j, using
subscripts for individual bits. Again q_j=q_(j+1)=n, the output
digits are 0 and n, and t_j=t'_j and h_j=h'_j are opposite.
Choose the last such row j. If j=s-1 then q_s=n forces U=0 or n.
By (6) we would have t=h, impossible.

Otherwise there are ell=s-1-j>=1 ordinary rows after j and we set
K=2^ell. In row j+1 the sum n and equal outgoing carries force
the output digits to be both zero or both n. Complement the layer
if needed so they are both zero, preserving (6). Its two incoming
carries are both one. During the remaining ell-1 ordinary rows all
outgoing carries are zero. Indeed after i further rows the sum is
at most $2(2^i-1)$, hence at most $`K-2<n`$ as $n\ge B$.

Let a,r be the integers formed by the last ell-1 bits of t',h,
respectively. From the two zero digits onwards we have q_s=a+r,
so U=q_s since this sum is below n. The difference of the prefixes
of t and h through j is an odd integer T. Row j+1 contributes
zero to the difference. Therefore

    t-h = K T-r,       |T| <= L/K-1,
    U+2(t-h) = 2K T+a-r.

Since |a-r|<K/2, this is nonzero and has magnitude strictly below
2L-1. This contradicts (6). We have proved h'=t throughout.

## 3. Lifting the congruence

Equation (4) now has zero correction term. Since B divides F,
G must be divisible by gcd(B^2,n) at every cut. At the stable cut
U=d and t=h=floor(J/2), by the repeating binary expansion J/B
of the middle fraction. This proves (1). For n=B^2 k, divide
by B and use 2L=1 modulo B to obtain (2).

In fact, when B^2 divides n the whole cut satisfies

    U = 4L h + 4D t     modulo B^2.                            (7)

This follows by solving L^2 U + L(t-h)-B h=0 modulo B^2.
A useful integer coordinate is A=(F-2B h)/B^2. It satisfies

    t = (A-h) mod L,    L U=B^2 A+(2B+1)h-t,
    V = floor((A-h)/L),          U=B^2 V+4L h+4D t,
    A' = k(2t+C)-D V-h-t,        h'=t.

For the first equality reduce B^2 A=L U+t-(2B+1)h modulo L.
The outward update follows from (3) or direct substitution.
It gives an alternative search with only the overflow bit left
to choose. The digit inequalities and exterior conditions still
matter.

## 4. Checks

The [verification program](../scripts/verify_one_overflow_congruence.py)
reconstructs every cut and transition of the period-three
languages from the digit labels. It checks (3) and (4) before
using the no-exception conclusion, including edges with neutral
sums. A separate pass uses literal digit carries for the other
single-overflow witnesses. The [report](../results/one_overflow_congruence.json)
includes counts, residue classes, and examples where B does not
divide n. Only the arguments above are needed for the theorem.

```sh
python3 -B scripts/verify_one_overflow_congruence.py
```
