# Two digits of growth at every fixed period above four

**Theorem.** Fix p>=5. Among integer bases, those admitting a
one-constant-run return with **two** overflows in p steps have
natural density zero. The fixed ends can have arbitrary widths.

The [matrix sieve](multiple-overflow-density.md) already proves a
quantitative bound at all odd periods. Here we prove the result
also at even periods, including equal gaps between overflows.
For example it applies to both schedules 000101 and 001001 at
period six. We do not assert a rate for the new cases. Period
four, where both gaps have length one, remains open for this
density question. See the [finite census](period-four.md).

The key issue is that the exterior vector need not generate the
matrix quotient. We follow the prime factors actually present in
the denominators of two real coordinates. These factors can only
accumulate. When they stay unchanged the real branching and the
number of parameter digits again balance exactly.

## 1. Splitting the two positions

Assume p>=6 is even. We can ignore finitely many small bases.
The [endpoint argument](multiple-overflow-density.md#1-matrices-for-one-schedule)
leaves positive gaps s_0,s_1 with s_0+s_1=p-2=2h. Put

    q=2^h>=4,    l_i=2^s_i,    D=q^2-1,
    R(x_0,x_1)=(l_1 x_1,l_0 x_0),       Q=R-I.

For each sign a=+1,-1 use the integer linear form and the modulus

    f_a(x)=l_0 x_0 + a q x_1,        D_a=|a q-1|.

Thus f_a R=a q f_a and f_a Q=(a q-1) f_a. The two forms have
determinant a signed power of two. The odd integers D_+,D_-
are coprime and multiply to D. In particular congruence modulo
Q^j is equivalent to congruence of f_a modulo D_a^j for each
sign. Necessity is immediate. For sufficiency, Q^(-j) of the
difference has both forms integral, hence dyadic coordinates,
and its coordinates also have odd denominators, so are integral.

Use [equations (2) through (5)](multiple-overflow-density.md#3-exact-cuts-then-real-coordinates)
of the matrix sieve. In particular the first real point is
x_1=Q^(-1) 1 in the open square, and

    Q y = r - R x,           0<y_i<1,     F=floor(r/2),
    A = F modulo Q,          U=Q^(-1)(A-F),
    A' = n r - R U + 2 F - t,             t'=F.                    (1)

Here F and t are in receiving order and n=b-1. The initial
integer vector is A_1=n 1 and t_1=0. A symbol is the integer
vector r. The floor is componentwise.

## 2. Prime factors cannot disappear

Call an odd prime z dividing D_a **active** at x when z divides
the reduced denominator of f_a(x). No other primes can enter
the denominators of x starting at x_1. If z is active, the
exponent in the denominator increases by exactly its exponent
in D_a at the next step, even before the digit conditions.
Indeed

    f_a(y)=(f_a(r)-a q f_a(x))/(a q-1).                            (2)

The numerator cannot lose its denominator factor because q is a
power of two. At the other sign the denominator is always prime
to z. Thus both individual coordinates have exactly the same
z-part in their denominators as f_a(x), by the inverse formulas
for the two linear forms.

There is at least one initially active prime, since x_1 is
strictly interior. Therefore even a provisional integer symbol
in the proof of the matrix sieve never leads to an integral
coordinate. This replaces the full-denominator hypothesis there.
For every fixed finite depth N, the real rules are necessary for
all sufficiently large bases. More explicitly the denominators
at depth j divide D^j, so the [same error estimate](multiple-overflow-density.md#3-exact-cuts-then-real-coordinates)
and size guard (4a) still work. Unequal outgoing carries cannot
affect such a prefix.

## 3. Holding the prime set fixed

Fix a finite symbol prefix. For each sign let d_a be the product
of the **full prime powers in D_a** whose primes are now active.
Use e_a=D_a/d_a, d=d_+ d_- and e=e_+ e_-. Thus d>1 and d,e
are coprime. Consider continuations with no new active primes.

At each step the D unrestricted real children reduce to exactly
d children. More generally there are d^j possible endpoints
after j steps, one per path. To see this, put M=-Q^(-1)R.
The unrestricted endpoints modulo integer vectors are

    M^j x + Q^(-j) v,       v modulo Q^j.                          (3)

They are distinct by the [grid argument](multiple-overflow-density.md#5-the-local-maximum-must-increase),
which only needs R invertible on the grid. Remaining free of
new primes at the endpoint is equivalent to

    f_a(v) = -(-a q)^j f_a(x) modulo e_a^j       for both signs.    (4)

The rational right sides have invertible denominators there.
The equivalence of the two quotient descriptions in Section 1
leaves d^j solutions. Monotonicity makes the same test sufficient
at the intermediate points. Any difference of distinct retained
endpoints has a nontrivial denominator at an active prime in
both coordinates, again by (2) or the forms of Q^(-j) v.

For an upper bound impose only the active part of the integer
condition in (1),

    f_a(A)=f_a(F) modulo d_a.                                      (5)

Operate with rational coordinates whose denominators are coprime
to d. The update remains well defined in this ring because (5)
cancels the only active denominator factors introduced by
Q^(-1). Genuine integer paths certainly pass this relaxed test.

Start the counting at a point x where every active prime already
has at least its full exponent in D. One extra step without
new activation always suffices, so we may split into finitely
many prefixes to impose this condition. Let m be the common
coordinate denominator of x divided by d. For our fixed prefix,
the current A is affine in n with vector slope Q x, by induction
from (1). Restrict n to a class modulo m where A is integral
and ignore classes with no possible prefix. This is legitimate
because m Q x is integral. We need not impose earlier conditions
again as we count extensions.

For z dividing d_a the quantity f_a(m Q x) is a unit at z by
the exact denominator calculation. Hence as n varies through
the next d possibilities in its class, the two residues in (5)
range exactly once over all d combinations. After each further
step without activation the coordinate denominator multiplies
by d and m is replaced by d m. Each of the d real symbols
therefore selects exactly one next digit of the parameter.
Populations counted with multiplicity have conditional mean
equal to their previous value.

## 4. The case with an active prime at both signs

We show that the proportion of parameter residues surviving
arbitrarily long without activation tends to zero. First assume
both d_a>1. The following details address the two changes from
the [local maximum argument](multiple-overflow-density.md#5-the-local-maximum-must-increase).

**Local data.** For H steps fix n modulo d^H. Allow A to vary
in the two projected residues f_a(A) modulo d_a^H. One step
of (1) spends one digit in each projection. Changing A by Q z
translates the next A by -R z, invertible at both active
projections. Every real path thus matches one initial residue
pair. A change of t can be compensated by changing A in its
class modulo the first projected digit. After at least H
parameter digits, any chosen path can attain every initial
residue pair for the next H steps by Section 3.

The real starting position is accompanied by the two residues
f_a(x) modulo e_a^H required by (4). In the local model vary
these independently of the real x. For fixed residues the
endpoint sets are given by (3) and (4). At one step (2)
determines the next residues at one digit less precision.
All real choices and earlier residues are consistent, since
(4) is exactly the iterated relation (2). We omit points on
cube-face crossings and work on open cells, as before.

**Steering.** From any actual starting position we can enter
any prescribed open ball in the square with any prescribed
pair of inactive residues of precision H, in a sufficiently
large number j of steps. Take one endpoint from (3) and (4).
First add an integer vector to give the desired residues.
This is possible by coprimality and the unit coefficients of
the forms. For each sign choose an active prime z_a dividing
D_a and the integer eigenvector w_a=(q,a l_0) of R. Now
translate the point by integer multiples of

    e^H w_a / z_a^j        for each sign.

These translations belong to Q^(-j) Z^2, preserve the desired
inactive residues and introduce no inactive prime. They span
a lattice of arbitrarily small mesh, because the eigenvectors
are independent. Thus a representative lies inside the ball.
By (3) and (4) it has the required history. In particular this
argument justifies treating the two inactive residues as freely
variable in the local maximum.

**Crossings.** Maximize the population at depth H over real
starting cells, inactive residues and one initial projected
class of A. Denote the maximum by P_H. These maxima are
nondecreasing by averaging over extensions, keeping any lifts
of the inactive residues. On a maximizing cell choose a path
and vary its endpoint y over its open image, with inactive
residues fixed to any needed precision by lifting the initial
ones. For a further j steps the retained translations in (3)
give an evenly spaced grid of d^j points in either coordinate
modulo one. Indeed their differences form a subgroup of order
d^j and projection to each coordinate is injective.

Some retained point crosses a face in the open image for
sufficiently large j. The normal of each such family is a row
of M^j, with spacing 1/d^j in the corresponding linear form.
The smallest expansion of M^j is bounded below by a constant
times (q/(q+1))^j by diagonalizing R, and d q/(q+1)>1.
There are no parallel normals for different depth-coordinate
pairs, since M is a nonzero scalar multiple of the strictly
positive invertible matrix J R. For two different maximizing
paths, the displacement of their y's has a denominator factor
z at an active sign. Applying M^j increases that denominator
exponent by j times the exponent of z in D. A difference of
translations Q^(-j) v can supply at most the latter exponent.
Thus the two crossings cannot coincide in either coordinate.

We can therefore cross exactly one face with one retained
point, avoiding earlier crossings. Its final r changes by
plus or minus Q times a coordinate vector. As in the matrix
sieve, twice the change in F=floor(r/2) is congruent modulo Q
to a signed coordinate vector. It has nonzero active projection
since both coefficients of each f_a are units at all odd primes.
Only one path changes and it requires a different final parameter
digit. If P_(H+j)=P_H, the conditional mean forces every
extension of the maximizing class to have exactly P_H paths
on this cell. The crossing contradicts this.

For each fixed depth there are only finitely many residue
choices, real cells and affine paths. Thus the required j
can be bounded independently of n. In particular for every
integer K a uniform finite horizon suffices for a local maximum
above K. Steering to one of the finitely many maximizing cells
and residue choices also takes a uniformly bounded number of
steps for this K.

## 5. When just one sign is active

At x_1 the two forms are (l_0+a q)/(a q-1). Write
s_0=h+u with |u|<h. At the minus sign there must be
an active prime unless u=0. Indeed q+1 would have to
divide 2^|u|-1, which is too small when u is nonzero.
At the plus sign the analogous condition is q-1 dividing
2^|u|+1. This is impossible for h>=3 since 2^(h-1)+1<2^h-1.
For h=2 the remaining exceptional possibility is |u|=1.

**Equal gaps.** If u=0, initially all primes of q-1 are active
and no prime of q+1 is active. The coordinates agree. Whenever
they agree, their next difference has denominator dividing q+1
by subtracting the two coordinate equations in (1). Until a
minus prime activates it must be an integer, hence zero. Thus
the two coordinates, symbols and carry integers agree along
each such prefix. With the actual integer test this is exactly
the scalar inward model with L=q, D=q-1 at each position.
Its [survival bound](two-sided-density.md#4-a-uniform-bound-for-survival)
tends to zero. A first activation gives a prefix with both
signs active.

**Unequal gaps at period six.** Rotate to gaps (3,1), q=4,
x_1=(1/5,3/5). The only active prime at first is five. While
three stays inactive we have 2x_0+x_1 integral. Indeed
f_+(x)=4(2x_0+x_1) can only have powers of three in its
denominator, and the coordinates have odd denominators. Here
the subscripts on x mean positions. Parameterize this circle by

    x=(v,{-2v}),        0<v<1,

where braces give fractional part. Its five retained children
have parameters w given by

    5 w = -4 v modulo one.                                        (6)

This follows by applying Q and R to (1,-2), their common
eigenvector with R eigenvalue -4. Conversely all five points
satisfy the real relation and have no factor three in their
denominators. Test (5) just at five. There is no extra
inactive residue to steer, as (6) already selects precisely
the permitted children.

The same local argument now uses intervals of v. From any
starting parameter the grid at depth j has spacing 1/5^j,
allowing steering into any prescribed open interval. From
an endpoint whose parameter varies on an open interval,
choose a sufficiently large j and an interior v with
(-4)^j v a half-integer but not an integer. No earlier
crossing of 0 or 1/2 is possible, by the exact power of two
in its denominator. Exactly one j-step descendant hits 1/2,
none hits zero. No other maximizing path can cross there
because its starting displacement is nonintegral with a power
of five as denominator. This single crossing wraps only the
second coordinate, changing the last required residue at five.
The same contradiction to constant population proves unbounded
local maxima, with a finite horizon for each K independent of n.

## 6. From a fixed active set to all histories

For a fixed prefix with both signs active, or in the circle case,
apply the population argument of Section 3 to paths introducing
no further prime. The digits here are those of the parameter
in a fixed class modulo m, read in radix d. At most 1/(K+1)
of all residues can ever exceed K through a given depth, by
the first such prefix and the conditional mean. After a bounded
initial segment, any positive population can be pushed above
K by a block of at most h_K further digits, for some fixed
h_K independent of the prefix length and parameter. This
uses the steering and local maximum already proved, with
the low digits of n fixed during each block.

For the remaining positive populations, the surviving proportion
therefore decays by a factor at most 1-d^(-h_K) per block.
Let depth tend to infinity and then let K tend to infinity.
The limiting surviving proportion is zero. At each fixed depth
these counts apply to natural density because the conditions are
periodic on a finite residue block and the finite small-base
exceptions from Section 2 have density zero. In the equal-gap
case the scalar bound gives the same conclusion for actual
paths without activation.

Finally use induction on the number of still inactive primes.
For a fixed prefix and any positive tolerance, choose a finite
depth so that paths without activation to this depth account
for less than that tolerance in upper density. Every remaining
path must activate a prime within this depth. There are finitely
many first-activation prefixes there. Each has fewer inactive
primes and contributes zero upper density by induction. The
initial one-step delay for full prime exponents in Section 3
costs only a finite split, with any immediate activations
already covered by the induction. Taking the tolerance to zero
proves the theorem. This reasoning does not require interchanging
a countable union with a natural-density limit.

## 7. Checks

The [arithmetic controls](../scripts/verify_two_overflow_density.py)
use exact fractions and enumerate every retained and activating
symbol at selected depths. They test both kinds of one-sign
behavior, full active projections and the case of a partially
active prime set with primes at both signs. Their finite ranges
are separate from the proof above.

```sh
python3 -B scripts/verify_two_overflow_density.py
```
