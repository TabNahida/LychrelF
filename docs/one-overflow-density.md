# Zero density of bases with one digit of growth per return

**Theorem.** Fix any period p. Among the integer bases b up to X,
the number admitting a fixed-boundary return with one growing
constant run and total length growth **one** is

    O_p(X / log log log X).

In particular the natural density is zero. The boundary widths are
unrestricted. No palindrome test is required for this exclusion.
The logarithmic saving is a conservative bound.

At period three every possible return of this kind has growth one.
Thus the [56 accepting bases in the finite range](one-run-period-three.md)
belong to a set of natural density zero even when arbitrarily large
bases and widths are allowed. This does not decide whether there
are infinitely many such bases. The result for fixed p does not
bound the union over unbounded periods, or the set of bases
admitting Lychrel numbers by other means.

The main idea is to read a path backwards, starting within the
constant middle. For any fixed number of layers and all sufficiently
large bases, the leading part of the reverse calculation is a
real map, and the carry choices are controlled by successive digits
of the base parameter. A surviving path has one child on average.
One must also prove that populations cannot stay bounded and
positive indefinitely on a positive proportion of parameter values.
Sections 4 and 5 give an elementary counting argument for this step.
It needs no independence between paths.

The [lifted congruence](one-overflow-congruence.md) independently
constrains the admissible residue classes and enabled a [larger
census](lifted-one-overflow.md) through one billion at period three.

## 1. One radial layer

By the [short-period obstruction](one-run-period-three.md#2-why-three-is-the-least-possible-period)
we may take p>=3. Rotate so the only overflow is last. Put

    n=b-1,    L=2^(p-1),    D=L-1,    B=2L-1.

At phase zero write the middle fraction as f=d/n=a/m in lowest
terms. By [middle doubling](one-run-base-bound.md), 0<f<1 and
m>1 divides B. In particular m is odd and coprime to D. There
are only finitely many f. Fix one and write n=mk, J=Bf.
Here k is an integer parameter of the base. For p=3 this k is
seven times the parameter of the period-three census.

Use [deferred cuts](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths).
At the inner cut pack the low carries of the ordinary phases into
the integer t and the high carries into h, earliest bit most
significant, both in [0,L). At the overflow write C for the low
carry, Z for the deferred high offset, and U=Z+C. The next cut
**outwards** has t',h',C',Z',U'. In particular -1<=U'<=n+1.
The canonical exterior requires U'=0. We use only necessary
conditions, allowing even noncanonical outer digits.

Suppose 0<Z<n and the two output digits at each ordinary row
have sum different from n. For the overflow, if its exterior
high carry differed from C, the low digit at phase zero would
be Z+C' plus or minus b, outside [0,n]. Thus that high carry
equals C. The overflow input sum is U+nC. The low and high
digits at phase zero are Z+C' and Z'+C, so their sum is U+U'.

In an ordinary row i let the two inside carries be t_i,h_i
(the corresponding bits of t,h). If the exterior high carry
differed from t_i, the two output digits would be 0 and n.
Hence the exterior high carry equals t_i. With q_i the input
sum, inversion gives

    q_i = b t_i + (q_(i+1)-h_i-t'_i)/2,
    t'_i = (q_(i+1)-h_i) mod 2.

Starting at q_(p-1)=U+nC, combine the p-1 rows and use q_0=U+U'.
The exact recurrence is

    r = 2t+C,
    L U' + t' = n r - D U + 2t - h,        h'=t.              (1)

The least nonnegative residue determines t'. Only the next
overflow bit C' is still free. Ignoring extra digit restrictions
can only enlarge the possible reverse tree.

## 2. From the first change to a real interval rule

At the stable cut U=nf, h=t=floor(J/2), C=J mod 2. Indeed the
stable carries are the repeating p binary digits of f=J/(2^p-1).
Equation (1) gives the same U,t,h at the next cut and permits
trying either next C. Staying with the same C just repeats the
stable cut. No exterior can be reached without a first flip of C.

Start the count immediately **after** this first flip, before
applying (1) to the changed cut. Index successive outward steps
by i starting at zero. Initially

    u_0=f,   U_0=nf,   t_0=h_0=floor(J/2),
    r_0=J+1 if J is even, or J-1 if J is odd.

At each step use the leading fraction

    u_(i+1) = (r_i - D u_i)/L.                               (2)

In particular u_1=f±1/L. Discard a path if this or any later
fraction is outside (0,1). For a surviving fraction u_i the
possible next symbols r, before the t_i restriction, are exactly

    D u_i < r < D u_i + L.                                   (3)

These are L consecutive integers. Every u_i has denominator
dividing m L^i and retaining the full odd factor m. This follows
by multiplying (2) by m L^(i+1) and reducing modulo m. In
particular D u_i is never an integer. Endpoints in (3) cannot occur.

Here is an explicit justification that these tests are necessary,
despite the ignored additive constants. To test N digits of k
we use r_0 through r_N. It suffices to take

    n > (2D+1) m L^(N+1).                                    (4)

By (1) the error |U_i-n u_i| stays at most 2D. The one-step
bound is D/L times the old bound plus 2D/L. Whenever u_i is
inside (0,1), (4) guarantees 0<Z_i<n. Whenever it is outside,
the distance to [0,1] is at least 1/(m L^i), contradicting
-1<=U_i<=n+1. In particular no exterior can yet have been reached.

For the ordinary rows start with the formal fraction u_i+C at
the overflow and replace a fraction v by t_j+v/2 at each reverse
ordinary row j. All retain the factor m in their denominators,
which divide m L^(i+1). The errors in the corresponding sums
relative to n times these fractions are initially at most 2D,
and at most half the preceding error plus one at every row.
Thus by (4) the sum being inverted cannot equal n, justifying
the ordinary-row hypothesis in Section 1 successively from the
last phase. The same estimates apply at the stable cut before
the flip, with zero starting error. This establishes (1) and (3)
through the required depth without assuming them at a neutral
column. For fixed N, only finitely many bases fail (4).

## 3. Residues and exact mean one

If u_1 is outside (0,1), there is nothing further to prove.
Otherwise begin with one path at u_1. Subsequent symbols
r_1,...,r_N must satisfy (3) and floor(r_i/2)=t_i. We count
paths with multiplicity, even if their integer cuts coincide.

For a prefix ending just before choosing r_i, i>=1, put

    A_i = L U_i + t_i,    lambda_i = m L^i u_i.

The prefix fixes k modulo L^(i-1) and all earlier t and h.
As k increases by s L^(i-1), A_i increases by s lambda_i,
by (1) and (2). Equivalently this follows by induction, since
the additive carry terms stay fixed through the preceding row.
For the first flip lambda_1=L a ± m is odd. For every later
step lambda_(i+1)=m L^i r_i-D lambda_i is odd too.

Thus t_i=A_i mod L takes each value exactly once as the next
base-L digit of k varies. Every one of the L symbols in (3)
has exactly one matching digit of k. Inductively each allowed
symbol path determines exactly one parameter residue at its
depth. At each prefix of k the sum of its L child populations
is L times its own population. In particular the mean population
at every depth is one. This statement allows very strong
correlations between different paths.

A stronger observation will allow us to force large populations.
At a node with i-1>=H the current n is fixed modulo L^H. The
next H digits of k put A_i in **any** prescribed class modulo
L^H, since lambda_i is odd. For the next H choices we can
therefore use a local model starting at any A modulo L^H,
with n fixed. Its state is (u,A,h). A child with symbol r uses

    t = A mod L,         floor(r/2) = t,
    u' = (r-Du)/L,       A' = nr - D floor(A/L) + 2t - h,
    h' = t.                                                   (5)

One digit of precision of A is spent at each step. Choices depend
only on its residue at the remaining precision. The maximum over
A for any fixed starting u is independent of the initial h. A
change of h can be compensated by changing A by a multiple of L,
because D is invertible modulo every power of L. In (5) a change
A -> A+Ls changes A' by -Ds and leaves t unchanged.

## 4. An unbounded local maximum, with a uniform horizon

Fix **any** integer n in the local model and, for convenience,
start with h=0. Allow u to vary in (0,1) excluding all grid points
j/D^s for nonnegative integers s. For a depth H let P_H be the
largest population over u and a common A modulo L^H. The tree of
all possible real symbols, when A is allowed to vary, has L
choices per step, each matching one next digit. This follows
directly from (5), since -D is a unit modulo L. Thus P_0=1 and
P_H is nondecreasing by averaging over extensions.

For fixed A, a path of length H has final fraction

    y=(v+(-D)^H u)/L^H,       v an integer.

Each validity inequality can change only at a point j/D^s with
s<=H. Thus a maximum is attained throughout an open interval I
of length D^(-H), apart from the excluded grid points. The
different length-H paths there have distinct y, differing by
nonzero multiples of 1/L^H. Indeed at every step the L possible
children are exactly the L points y in (0,1) with L y equal to
-Du modulo one. After s steps the full set is precisely the
L^s points satisfying

    L^s y = (-D)^s u mod 1.                                  (6)

To see distinctness inductively, two parents differ by a multiple
of 1/L^(s-1), which multiplication by D cannot erase modulo one.
There are exactly L^s choices.

We claim

    P_(3H+2) > P_H.                                           (7)

If equality held, every extension of the maximizing residue to
every depth through 3H+2 would have the same population P_H
throughout I. This follows from the mean and the upper bound.

Choose one of the paths realizing P_H and vary its y over I.
Its interval has length 1/L^H. Put j=2H+2. Since D^j>2 L^H,
there is an interior value y_*=a_*/D^j with a_* not divisible
by D. At its corresponding u_* no earlier inequality in this
path changes. No other length-H path can have a grid point at
the same u_*, since the difference of their y's has denominator
dividing L^H and is nonintegral.

In the next j-1 steps from y_* there is no earlier grid crossing.
At exactly depth j-1, among **all** real descendants, precisely
one has D times its fraction integral. Indeed, by (6) such a
fraction must be q/D with

    L^(j-1) q = (-1)^(j-1) a_* mod D.

There is a unique q in 1,...,D-1. This descendant's symbol path
matches one extension of the common residue to depth H+j-1.
As u crosses u_*, its last allowed interval (3) exchanges a
single integer r for r+L or vice versa. Those two symbols require
different last digits since their values of floor(r/2) differ
by L/2. No other path changes there. Hence for one fixed extension
to depth H+j the population differs on the two sides of u_*,
contradicting constancy. The comparison is between nearby
nongrid points, so no convention about equality at u_* is used.
This proves (7).

Iteration shows that H=3^K-1 suffices for P_H>=K+1, uniformly
in n. From **any** starting fraction of Section 3 one can first
spend H steps steering it into a maximizing interval I. The grid
in (6) has spacing L^(-H)<D^(-H) and every chosen symbol path
is attainable. The next H steps realize the maximum there,
compensating for h as in Section 3. For an actual prefix of k
of length at least H, n modulo L^H is already fixed, so it
does not change during the steering. The other paths at the
prefix can only increase the resulting population.

## 5. Counting the surviving parameters

Fix K>=1 and H=3^K-1. Give all L^N residues of k equal weight.
The fraction whose population **ever** exceeds K through depth
N is at most 1/(K+1). Group these residues by their first such
prefix. These groups are disjoint, each has final mean at least
K+1 by Section 3, and the overall final mean is one.

In the remaining prefixes, after the initial H digits, every
positive population can be made to exceed K with some block
of 2H more digits, by Section 4 applied to just one path. Zero
populations stay zero. Hence for N>=H the fraction of surviving
residues at depth N is at most

    1/(K+1) + (1-L^(-2H))^floor((N-H)/(2H)).                 (8)

First let N tend to infinity and then K tend to infinity. For
each fixed N the finite exceptions in (4) have density zero.
Thus so do the bases for the fixed fraction f. A finite union
over f proves the qualitative theorem.

For a rate, take N=floor((log_L X)/2) and
K=floor(log_3((log_L N)/8)) for sufficiently large X. Then
H<=(log_L N)/8 and L^(-2H)>=N^(-1/4), so the second term in
(8) is o(1/K). Counting an incomplete block of parameter residues
costs at most L^N, and the bases below (4) contribute O_p(L^N).
Both are O_p(sqrt(X)). Since K has order log log log X this
gives the stated bound.

## 6. Reproducible finite checks

The [arithmetic controls](../scripts/verify_one_overflow_density.py)
compare the packed inverse with literal column equations, count
paths using both integer and real rules, and test the local grid
and extension properties. The [report](../results/one_overflow_density.json)
illustrates finite depths at periods three through seven, with
92,544 parameter residues and 460,672 literal layer comparisons.
None of these finite samples is used
to infer the zero-density conclusion.

```sh
python3 -B scripts/verify_one_overflow_density.py
```
