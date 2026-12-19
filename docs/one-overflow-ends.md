# Exact end lengths with one overflow

**Theorem.** Consider a fixed-boundary return of period p with one
growing constant run and one overflow. Start phase zero immediately
after that overflow. Take any accepting radial path and remove all
trailing stable padding loops. Let w be its remaining width in
pairs. When every copy of the middle digit contiguous with the
growing run is absorbed into it, the fixed left and right lengths
are exactly

| Phase | Left | Right |
| --- | ---: | ---: |
| 0 | w | w |
| 1 through p-1 | w-1 | w-1 |

Thus unequal lengths cannot reduce the total fixed width. When all
phases avoid palindromes the phase-one word with its middle removed
already starts such a Lychrel family. The proof below permits arbitrary
bases, periods and finite widths within the stated mechanism.

**Sharp consequence for period three.** Consider canonical literal
formulas W(k)=U d^k V, with fixed digit strings U,V and k>=0,
whose reverse-and-add returns in three maps to W(k+1). Require
positive canonical words and no palindrome at any time. Across
all integer bases the minimum length of W(0) is **18 digits**,
attained by exactly two formulas in **base 9213**, the N and M
of the [elementary proof](one-run-period-three.md#1-an-18-digit-example-and-an-elementary-proof).
They are consecutive phases of the same orbit. The smaller
initial integer, in decimal notation, is

    76230621770439473748184958173324645753214220825228935260965910072586008

Its reversal is taken in base 9213. The minimum here is over
literal formulas. It says nothing about arbitrary earlier seeds,
other periods, or Lychrel numbers in base ten.

## 1. The two innermost layers

Put n=b-1, L=2^(p-1), B=2L-1. Use p>=3 and the notation for
one overflow in the [density argument](one-overflow-density.md#1-one-radial-layer).
Write d_i for the middle digits, d=d_0, and e_i for the stable
carry bits. The reduced denominator m of d/n divides B and n.
The [digit-sum condition](one-run-reverse-automaton.md) implies
m divides d, hence m^2 divides n. In particular d and n-d
are each at least n/m>=m>=3. The [endpoint bound](universal-exterior-growth.md)
requires b>=L. Equality would give gcd(n,B)=1, so n>=L.

Index the overflow by s=p-1. At an inner cut write C,Z for
the overflow low carry and deferred offset. At the stable cut
C=e_s, Z=d-e_s. Invert this cut. Since 0<Z<n, the exterior high
carry equals C and q_s=Z+bC=2d_s. Every ordinary row in reverse
then has the stable pair sum and both exterior carries equal to
the corresponding e_i, by the inverse equations. The only freedom
at the preceding cut is its low overflow bit c. Its offset is d-c.
When c=e_s the whole edge is a padding loop. The other choice is

    c=1-e_s,      epsilon=1-2e_s.

The innermost pair of phase zero is then d+epsilon on the low
side and d-epsilon on the high side. Every other phase has its
middle digit twice at this pair. The preceding cut cannot be
the exterior because d-c>0. Thus w>=2 and there is a penultimate
layer to examine.

At this penultimate layer the inner low overflow bit is 1-e_s
and its offset d-(1-e_s) is also strictly between 0 and n.
The overflow input sum is now

    q_s = d+n(1-e_s) = 2d_s + epsilon n.

Invert the remaining rows in order i=s-1,...,0. For q_(i+1)
strictly between 0 and 2n and different from n, the outer high
carry must be e_i. The two output digits have difference at
most one, and

    q_i = floor(q_(i+1)/2)            if e_i=0,
    q_i = n + ceil(q_(i+1)/2)         if e_i=1.                (1)

In particular q_i cannot be n while the stated strict inequalities
hold at its input.

Here is why neither endpoint 0 nor 2n can be hit. A run of r
equal bits in the repeating carry sequence implies 2^r<m.
Indeed the corresponding middle fraction or its complement is
less than 2^(-r) and at least 1/m. A reversed run of r zeros
applies r floor halvings to q. A reversed run of r ones applies
them to 2n-q. At the start the relevant distance is at least m.
At each change of bit the new relevant distance is at least n
by (1). Thus every run leaves positive distance. Initially q_s
is strictly interior and different from n, so this also justifies
all inversions in (1).

Let Delta_i=q_i-2d_i. Each step preserves the sign of Delta_s
and leaves magnitude at least floor(|Delta_(i+1)|/2). More
precisely, the two output digits differ from d_(i+1) by the
floor and ceiling halves of Delta_(i+1), in some order. This
follows from their sum and their difference of at most one.
Starting with |Delta_s|=n and using n>=2^s, even the last
halving leaves magnitude at least one. Thus at this penultimate
pair **both** digits of every phase 1 through s differ from
their middle digit.

There is also a phase-zero mismatch at the penultimate pair.
Its low digit is d-(1-e_s)+c' for a bit c'. If epsilon=1 it is
at most d and q_0>2d. If epsilon=-1 it is at least d and q_0<2d.
In both cases the high digit is strictly on the other side.

This proves the exact end lengths by looking at the last
nonmiddle digit on each side of the arbitrarily long constant
interior. Such digits cannot be absorbed by changing the
parameter origin. The argument requires no assumption that
the two fixed ends in an initial description were balanced.

## 2. The empty middle is allowed at phase one

Write A(k) for phase zero at the common cut, and N_i(k) for
phase i>=1 with just the two width-(w-1) ends and a middle of
length k. The usual identities for large k are

    T(A(k)) = N_1(k+2),
    T(N_i(k)) = N_(i+1)(k)       for 1<=i<s,
    T(N_s(k)) = A(k-1).

Each holds throughout its nonnegative range by the affine
geometric-series identity for values and fixed-width reversals.
The last equation at k=0 requires one more observation.
In A the central block has high digit d-epsilon, then k copies
of d, then low digit d+epsilon. Its value is

    (d-epsilon)b^(k+1) + db(b^k-1)/(b-1) + d+epsilon.

At k=-1 this is d, with place multiplier b. Its reversed
expression gives the same d. Consequently A(-1) in both
affine expressions is the actual word with that block replaced
by a single d. Its outer ends have length w-1. It has a mismatch
by the penultimate-pair argument above. All other phases keep
their fixed mismatches when their middles become empty.

It follows that every N_i(k) returns in p steps to N_i(k+1)
for all k>=0, with no exceptional starting values. A(k) also
returns to A(k+1) throughout k>=0. The unequal innermost pair
of A prevents writing A(-1) as the empty-middle member of that
same literal formula.

## 3. Global minimum at period three

A formula U d^k V has fixed ends in all subsequent phases for
sufficiently large k. This follows from the [one-run coefficient
map](one-run-boundary-dynamics.md), or by propagating the stable
carry through a sufficiently long constant middle. Trim any
central padding independently on the two sides. The theorem
requires at least 2w-2 fixed digits. The [all-base minimum
width](one-run-period-three.md#2-why-three-is-the-least-possible-period)
is w=10, uniquely at b=9213. Its useful graph is a single path of
ten edges followed by the padding loop. Hence equality forces
phase one or two of exactly this path and no padding. The two
formulas are attained by Section 2.

Only base 3921 accepts below 9213. There w>=16 and even
3921^29 exceeds 9213^18. Every accepting base above 9213 has
w>=11. Thus the smaller of the two 18-digit words also minimizes
the integer value in this class. Its first digit 3071 is smaller
than the other first digit 6141.

The [finite checks](../scripts/verify_one_overflow_ends.py)
inspect every allowed last two layers in the saved period-three
languages, including returns that leave a terminal before their
last visit. They also check the empty middles and the displayed
minimum by direct integer addition. The local proof above handles
all periods without finite enumeration.

```sh
python3 -B scripts/verify_one_overflow_ends.py
```
