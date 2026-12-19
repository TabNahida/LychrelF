# A density theorem independent of the overflow gaps

**Theorem.** Fix a period p and a growth g with

    p>2g>=2,         gcd(g, 2^(p-g)-1)=1.                           (1)

The set of integer bases admitting a one-constant-run return
of that period and growth has natural density zero. There is
no condition on the arrangement of the overflows or on the
finite boundary widths. No palindrome test is needed.

In particular this covers every power of two as growth, and
growth three at every even period above six. For p=5 it covers
all growth rates apart from finitely many small bases. For
p=6,8,10,12 it covers all growths strictly below p/2. At p=7
with growth three the gcd is three and this argument does not
apply. No conclusion for g=p/2 is drawn.

For g=1 see the [two scalar sieves](two-sided-density.md).
The [matrix sieve](multiple-overflow-density.md) proves a
quantitative bound under a further condition on the gaps.
Here we remove that extra condition. The [two-position proof](two-overflow-density.md)
illustrates the active prime idea in a plane. The new issue
in higher dimension is that the accessible points may lie
in a proper subspace modulo integers. Several coordinates can
cross faces at exactly the same time. We show how to choose a
crossing that changes a required residue even in that case.

## 1. Notation and finite grids

We may take g>=2. At a fixed period only finitely many bases
allow adjacent overflows, by the [endpoint argument](multiple-overflow-density.md#1-matrices-for-one-schedule).
Fix one of the remaining schedules. As there, put m=p-g,
let s_i>=1 sum to m, and set

    l_i=2^s_i,     L=2^m,       D=L-1,        n=b-1,
    (R x)_(i+1)=l_i x_i,        Q=R-I,        J=sum_(k=0)^(g-1) R^k.

Subscripts are cyclic. Thus R^g=L I and Q J=D I.
Write Z for the integer lattice of dimension g. Work modulo Z
when discussing points, taking real coordinates in (0,1) when
using digit inequalities. Set

    G_j = Q^(-j) Z / Z,       |G_j|=D^j.

This is cyclic. Indeed, for a coordinate vector e_0,

    J^j e_0 = g^(j-1) J e_0 modulo D       (j>=1).

The entries of J e_0 are powers of two. Thus each coordinate
of Q^(-j)e_0 has reduced denominator D^j by (1). In particular
**every coordinate distinguishes all points** of G_j, and
the order of a point is its reduced denominator in any one
coordinate. Applying R preserves orders. The map Q from
G_(j+1) onto G_j has kernel of order D. Consequently if a
prime z divides the order of Q y, its exponent in the order
of y increases from that in Q y by exactly its exponent in D.

For a divisor d of D comprising full prime powers, call the
part of a finite quotient supported at primes dividing d its
d-part. Projection means taking this component under the usual
coprime decomposition. We use the identification

    Z / Q^j Z   ->   G_j,           u -> Q^(-j)u modulo Z.

A generator on the d-part at level one generates it at every
level. This follows by reducing the cyclic quotient to level
one. Elements with denominators coprime to d may be reduced
on the d-part by inverting those denominators.

## 2. The process with active primes

Use the [exact carry derivation](multiple-overflow-density.md#3-exact-cuts-then-real-coordinates)
in receiving order. Starting with x=Q^(-1)1, A=n 1, t=0,
an integer symbol r gives

    Q y = r-R x,        0<y_i<1,          F=floor(r/2),
    A = F modulo Q,     U=Q^(-1)(A-F),
    A' = n r-R U+2 F-t,                    t'=F.                    (2)

The floor is componentwise. The new real point is y. Each
unrestricted step has D choices on the torus. After j steps
the D^j endpoints are precisely

    Q^j y = (-R)^j x modulo Z.                                    (3)

There is one path per endpoint. Distinct parents differ by
a nonintegral grid displacement which R cannot turn into an
integer vector. This proves the assertion by counting.

A prime dividing the order of the real point modulo Z is
called active. At the first point there is at least one since
every coordinate of Q^(-1)1 is strictly between zero and one
by p>2g. Active primes remain active and gain their full
exponent in D at each step by Section 1 and Q y=-R x modulo Z.
This applies even to provisional symbols in deriving (2).
In particular all coordinates at depth j have nontrivial
denominator dividing D^j. The [error bound and size guard (4a)](multiple-overflow-density.md#3-exact-cuts-then-real-coordinates)
therefore still rule out an integral face or unequal outgoing
carries for any fixed number of layers and all sufficiently
large n. This is the only change needed in the derivation of
(2). A short accepting path can be padded by stable loops.

Fix a finite prefix and follow continuations without any new
active prime. Put d equal to the product of the full prime
powers in D at the currently active primes. Then d>1.
After j steps there are exactly d^j retained real paths.
In (3) we need the endpoint to have order supported at d.
On this part the equation is surjective with kernel of size
d^j, as follows by restricting Q^j on a sufficiently large
grid. On all other parts the endpoint must vanish. Monotonicity
of the prime set shows that this endpoint condition suffices.
Differences of retained endpoints thus have order supported at d.

For an upper bound require the congruence in (2) only on the
d-part. This keeps the denominators of A prime to d. In fact
projected divisibility by Q clears the corresponding primes
when computing U. Start after every active prime occurs in the
current point's order to at least its exponent in D. One
additional step without activation always suffices.

If the current order is d M, then Q x has order M. With past
symbols fixed, A is affine in n with slope Q x by (2). Split
n into classes modulo M. Retain only classes in which the
prefix can give integral A. The shift in A when n increases
by M is the integer vector M Q x. It generates the d-part
modulo Q because its image in G_1 is M x of order d. Thus
each retained real symbol selects exactly one of the d next
digits of n in this progression. At the next point M is
replaced by d M. The population of retained paths, counted
with multiplicity, has mean one at every depth. The mean at
the children of any parameter prefix is its own population.

After H digits, n is fixed modulo d^H. For one chosen path
the next H digits put A in any prescribed class on the d-part
modulo Q^H. Conversely, with n fixed modulo d^H, every path of
H symbols selects one such class of A. Indeed changing A by
Q u keeps the first test and changes A' by -R u, invertible
on the remaining quotient. A change in initial t can likewise
be compensated by such a change of A. This gives a local
model with freely chosen initial A and fixed n.

## 3. The real subspace and steering

We give the needed lattice details explicitly. Factor the
characteristic polynomial X^g-L of R into distinct monic
irreducible factors over the rationals. They have integer
coefficients by Gauss's lemma. At each prime z dividing D,
the polynomial is square-free modulo z, since z does not
divide g L. Exactly one factor f has z dividing f(1).
Let V be the direct sum of the rational invariant spaces
ker f(R) for the factors selected by at least one **active**
prime. Use their real spans when considering open sets.
The decomposition follows from the relatively prime factors,
or directly by diagonalizing R over the complex numbers.
Put

    Gamma = V intersect Z,      E=|det(Q restricted to V)|.

The lattice Gamma has full rank in V, is preserved by R and
Q, and embeds V/Gamma into the original torus. The determinant
E is the product of |f(1)| over the selected factors, so
E=d e with gcd(d,e)=1. The subgroup Q^(-j) Gamma / Gamma
has order E^j and injects into G_j. Its d-part is the entire
d-part of G_j by the orders. In particular every real point
of the fixed-prime process belongs to V/Gamma.

Represent the starting point by a lift xi in V. For actual
points take a rational lift of order supported at d. To
specify a local model for H steps, use the real xi in an open
chart and also its residue beta on the **e-part** of
Gamma / Q^H Gamma. These data can be varied independently.
Changing the lift by a lattice vector translates both data.

Here is the precise rule. Write a child's lift as

    eta = Q^(-1)(v-R xi),               v in Gamma.

Use v modulo Q Gamma. Retain choices with v=R beta on the
e-part modulo Q. For the next residue use Q^(-1)(v-R beta)
with one fewer digit of precision. If eta is translated by a
lattice vector translate its residue as well. This rule merely
keeps the e-part free of denominators. For an actual starting
point, staying in V/Gamma also rules out all primes of D/E
since Q is invertible there. There are d choices at each
step. In j steps the allowed translations of any one endpoint
are the d-part of Q^(-j) Gamma / Gamma. This also holds with
formal local data, by composing the rule modulo Q^j Gamma.
To compute r in (2), use the representatives of parent and
child with each coordinate reduced to (0,1).

**Steering lemma.** Given any actual starting point and any
prescribed open ball of lifts in V with a prescribed residue
on the e-part to precision H, a retained real path reaches
these data in a bounded number of steps, uniformly over the
starting point.

Indeed take any retained endpoint at depth j and choose its
lift. Add a vector of Gamma to give the desired residue.
One may now translate by e^H times any vector of Q^(-j) Gamma
of order supported at d modulo Gamma. Such translations
preserve the residue, since the denominator is a unit there.
They provide a lattice of mesh tending to zero, as follows.

In each selected space ker f(R) of dimension a use its own
intersection lattice with Z. For a selecting prime z, its
level-j grid contains a subgroup of order at least z^j.
Represent these points in a fundamental parallelepiped.
Partitioning the parallelepiped into fewer than z^j equal
small boxes gives a nonzero difference w of norm
O_f(z^(-j/a)), still of order supported at z. Its a vectors

    w, R w, ..., R^(a-1) w

are rational and independent by irreducibility of f. They
remain allowed translations and have the same order of
magnitude in norm. Combining these bases over the selected
spaces and rounding real coefficients proves the mesh claim.
For fixed H the multiplier e^H is harmless. This proves the
lemma and the asserted freedom in the local data.

## 4. Local maxima and possible crossings

Fix n in the local model. Take the maximum P_H of the
population at depth H over one initial d-part of A, and
over starting lifts and their e-residues. The initial t is
immaterial by Section 2. Use generic real points, omitting
the countably many hyperplanes on which some coordinate of
a starting point or descendant meets an integer. None of the
actual paths has such a face. At fixed depth only finitely
many hyperplanes are needed on a fundamental domain. All
comparisons and projected symbols are constant on open cells.
Use any open charts necessary to cover the torus, avoiding
chart boundaries in the interior of the chosen cells.

We have P_0=1 and the maxima are nondecreasing. Each lift of
the initial e-residue to higher precision has the same trees
through the previous depth. Averaging over the d extensions
of A gives back the old population. Thus if P_(H+j)=P_H,
every extension of a maximizing class must have exactly P_H
paths at every intermediate depth, on the entire maximizing
cell and for any lift of the chosen e-residue.

Choose one path on that cell and vary its endpoint y on a
small open ball of lifts in V. This is possible because the
linear part of the H-step map is M_0^H, where

    M_0 = -Q^(-1) R

is invertible. For any chosen coordinate i, the j-step
endpoints from y are translates of M_0^j y. Projected to
coordinate i they give a grid modulo one of spacing d^(-j)
by Section 1. In fact at every depth any two distinct allowed
paths from the same local data differ in **every** coordinate
by a rational number with a nontrivial odd denominator
supported at d. This includes continuations from distinct
maximizing paths.

As j grows, the i-th coordinate of a j-step endpoint can hit
any prescribed dyadic value modulo one inside this open ball
of starting lifts. To see this write A_0=L^(1/g)>2. Rescaling
the coordinate axes conjugates R to A_0 times a cyclic
permutation. The smallest expansion of M_0^j on V is at least
a fixed positive constant times (A_0/(A_0+1))^j by
diagonalization. Every coordinate functional on V is nonzero
by the active grids. The variation in that coordinate thus
eventually exceeds the grid spacing, since d>=3. This works
for every lift of the e-residues.

### Different depths when the dimension is at least two

Write u_i for the i-th coordinate functional on V. We show
that u_i M_0^j and u_k M_0^h cannot be proportional for j>h.
Indeed u_k is a nonzero rational multiple of u_i R^s for
some s, and the R-translates of u_i span the dual of V.
Proportionality with factor necessarily rational would imply

    M_0^(j-h) = c R^s    on V

by commutativity. In a basis of Gamma this would make an
invertible power of R proportional to R^s Q^(j-h). Reduce
modulo any active prime z after clearing the rational scalar
to two relatively prime integer coefficients. R is invertible
modulo z. The reduction of Q^(j-h) has rank dim(V)-1, strictly
between zero and full rank. In fact the characteristic
polynomial of R on V is square-free modulo z and has the
simple root one. Whether either coefficient vanishes or
neither does, equality is impossible.

Within one depth, group indices i by proportionality of u_i.
These classes are permuted by cyclic shift, so each class has
size dividing g. In one class write

    u_i = sigma_i 2^a_i u,       sigma_i in {1,-1},       a_i>=0,    (4)

with u one of the coordinate functionals and min a_i=0.
Indeed a proportionality between positions s steps apart
makes one coordinate functional a left eigenvector of R^s.
Raising to the g-th power shows the corresponding rational
eigenvalue has absolute value a power of two. The intervening
l_i are themselves powers of two. This proves (4).

## 5. A simultaneous crossing that changes the digit

Work first in dimension at least two. Let N_k be the number
of positions in the chosen class with a_i=k. Select the
**largest** k with d not dividing N_k. Such a k exists, since
the class size divides g and gcd(d,g)=1. By Section 4 we can
arrange at a sufficiently late depth j for one endpoint on
the selected path to have u equal to an odd multiple of
2^(-k), on a hyperplane crossing the open ball. For k=0 this
means an integer. We can choose a point of this hyperplane
away from all other classes and earlier crossings. The other
normals are not parallel by Section 4. Another endpoint in
the same class cannot meet a face there, since this would
give a dyadic difference in coordinate u. At the specified
endpoint **exactly the positions with a_i>=k wrap**.

To see the effect on the last required digit, use the linear
functional w modulo d with

    w_0=1,           l_i w_(i+1)=w_i modulo d.

It exists since L=1 modulo d, and all entries are units.
It vanishes on Q Z, and identifies the d-part modulo Q.
Moreover w_i sigma_i 2^a_i has the same value for every i
in (4), modulo d. Indeed take v/d in the active subgroup of
G_1 of order d, with v in Gamma. Then v_i is a unit modulo
d for every i, and Q v=0 modulo d. Therefore w_i v_i is
constant, and we can divide by u(v), also a unit.

Let B_i be the parity of the last symbol r_i. As the endpoint
crosses, the change of r is Q times an integer vector.
Exactly the wrapping positions flip their parity because all
l_i are even. At positions of the **same magnitude** 2^a_i,
the changes in parity are equal up to the signs sigma_i.
Here is a check taking account of the choice of representatives.
If u_i=epsilon u_h on V for epsilon=1 or -1, then also
u_i R=epsilon u_h R. For the representatives x,y in the
open cube before the crossing, both (R x)_i-epsilon (R x)_h
and (R y)_i-epsilon (R y)_h are even integers. This follows
by lifting to V and using the even entries of R. And
y_i-epsilon y_h is zero for equal signs and one for opposite
signs. Since r=R x+R y-y, the two old parities agree for equal
signs and differ for opposite signs. The simultaneous flips
have exactly the asserted relation.

Consequently the contribution to w times the change in B
at each level a_i=h>=k is, up to a common unit, plus or
minus 2^(-h) N_h modulo d. The terms above k vanish and
the term at k does not. Since 2 F=r-B, the final required
class of F changes. This calculation does not require any
assumption on the last bits at different magnitudes.

All earlier steps are unchanged near the chosen crossing.
Exactly one path exchanges its last digit requirement. Thus
some extension of the maximizing initial class has different
populations on the two sides. This contradicts the constancy
in Section 4. It proves P_(H+j)>P_H.

## 6. The one-dimensional cases

If dim(V)=1 then R acts there by a rational eigenvalue
lambda=+q or -q, where q=2^h, m=g h and h>=2. Use the first
point of the process, which belongs to V/Gamma even when
considering the active set after a later activation. It lies
in the level-one grid there, so its order divides |lambda-1|.

The numerator W_0 of its first coordinate over D is the sum
of g distinct powers of two with exponents in [0,m). They
come from the successive partial sums of gaps around the
cycle starting at exponent zero. In this m-bit word the
cyclic gaps between the ones are exactly the prescribed gaps
up to order of reading. As 0<W_0<D, we have

    W_0 = a D / |lambda-1|,         0<a<|lambda-1|.

* If lambda=q, this is g copies of the h-bit word a. Its
  weight forces a single one per copy. All gaps are h.
  Along paths with no activation the real coordinates all
  agree. Because the signs and weights are equal, the symbols
  in (2) are equal across positions as well. This case also
  follows from the crossing argument below with a single
  magnitude.
* If lambda=-q, g is even. Now W_0 is g/2 copies of the
  2h-bit word (q-1)a. This word consists of a-1 followed by
  q-a, two complementary h-bit words. Its weight is h, so
  h=2. For a=1,2,3,4 these blocks are 0011, 0110, 1001,
  1100. Thus gaps 1 and 3 alternate. The coordinates on V
  have absolute coefficient 1 or 2 after choosing the
  smallest as u, by R v=-4 v. Each magnitude occurs g/2
  times.

In both cases the largest magnitude 2^k occurs a number of
times coprime to d. Cross at an odd multiple of 2^(-k)
as in Section 5. It remains to check absence of earlier
coincident crossings, since the different-depth argument
does not apply in dimension one. On the line the endpoint
parameter at depth j has the form

    (-lambda/(lambda-1))^j u(y) + a rational of odd denominator.

At the crossing the reduced denominator of u(y) has exactly
2-adic exponent h j+k when k>0. For k=0 we must ensure the
numerator after subtracting the translation is odd. In that
case all gaps are equal, E=q-1, and the initial point
(1/(q-1),...,1/(q-1)) already activates every prime of E.
Thus d=E and the translations give the entire grid modulo
one of denominator E^j. Choose u(y) with q^j u(y) an odd
integer in the open interval, possible for large j. Exactly
one endpoint crosses an integer there. In either case for
any earlier depth i<j the exponent is h(j-i)+k>k, so no
earlier coordinate reaches an integer. Other maximizing
paths have the same exponent by the odd denominator of
their displacement. All other endpoints at the same depth
are again separated by a nonintegral odd-denominator
difference. Section 5 therefore gives strict growth of the
local maximum on the line too.

## 7. Counting bases

For each fixed K there is a finite H with P_H>K uniformly
in n. Indeed at each previous horizon there are only finitely
many cells, discrete residues and affine paths. The crossing
depth for any one chosen ball in Section 4 or interval in
Section 6 has a uniform bound over all lifts. Take the maximum
of these bounds and iterate. The steering lemma also gives a
uniform bound for reaching a maximizing cell with its residue.
For a fixed starting prefix no rates are needed.

Apply the [population argument](two-overflow-density.md#6-from-a-fixed-active-set-to-all-histories).
Among parameter residues in one progression of Section 2
at most 1/(K+1) ever exceed population K through a given
depth, by partitioning at the first such prefix and using
conditional means. After H initial digits, from any positive
population one can steer a single path and then realize a
local maximum above K in at most h_K digits, with h_K fixed.
The low digits of n needed in the local model stay fixed.
Thus each block of h_K digits multiplies the proportion still
positive without having exceeded K by at most 1-d^(-h_K).
Let the number of blocks tend to infinity and then K tend to
infinity. This gives zero upper density for survival without
introducing another prime. At every finite depth we use only
finitely many periodic classes and a finite small-base
exception from Section 2.

Induct on the number of inactive primes. For a fixed prefix
choose a finite depth at which continuations with no new
active prime contribute less than a given tolerance. Any
other continuation activates a prime by this depth. There are
only finitely many possible first-activation prefixes there,
each of zero upper density by induction. The possible initial
one-step delay for full exponents in Section 2 costs the same
kind of finite split. Sending the tolerance to zero proves the
theorem, including arbitrarily late activations. Finally take
the finite union of schedules.

## 8. Independent controls

The [control script](../scripts/verify_active_prime_density.py)
solves for real points by direct cyclic substitution. It checks
24,840 edges, including changes of active prime set and projected
integer congruences. It also compares first and second layers
to chronological digit equations in 15 cases. Five explicit
crossings include simultaneous wraps in two and four positions
and a proper plane given by R^2 v=-16v with gaps (5,1,1,1).
There D=255 and the initial active part is 17.

The [report](../results/active_prime_density.json) also counts all
cyclic positive-gap schedules with g>=2 and 2g<p<=18. Of these,
539 satisfy the earlier matrix condition. Another 152 satisfy
(1) with a non-generating initial vector. This count includes
the cases previously handled in the separate two-position
proof. The remaining 252 fail (1). These are counts of
schedules, with no claim of existence for their digit families.
The calculations serve as checks on the argument and do not
supply its infinite steps.

```sh
python3 -B scripts/verify_active_prime_density.py
```
