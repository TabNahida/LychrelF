# Zero density for two overflows at odd periods

**Theorem.** At any fixed odd period p, the number of integer bases
b<=X admitting a one-constant-run return with growth **two** is

    O_p(X / log log log X).

The widths of both finite ends are unrestricted. In particular, the
set of bases admitting a **period-five** return of this kind has
natural density zero, allowing **every** growth rate. Indeed for
b>=5 only growth one and two are possible at that period, and
[the growth-one theorem](two-sided-density.md) handles the first.

There is a more general criterion for schedules with any number
of overflows. It includes, for instance, **all growth-three
schedules at period eight**, apart from finitely many small bases
that do not affect density. The argument neither assumes nor
proves that the sets being estimated are infinite.

The two positions at which length increases can interact. Reading
the trajectory backwards would require two low carry bits from
one parameter digit. Instead we move **inwards from the exterior**.
A matrix with odd determinant describes the coupled carries. Under
an explicit coprimality condition a single digit in the determinant
radix selects the necessary residue of all the carry integers.

## 1. Matrices for one schedule

Consider g>=2 groups around the time cycle. In group i there are
s_i>=1 ordinary steps followed by an overflow. Use indices modulo
g, and put

    p=sum_i (s_i+1),      l_i=2^s_i,     L=product_i l_i,
    D=L-1,                n=b-1.

Suppose p>2g. On g-component column vectors define

    (R x)_(i+1) = l_i x_i,       Q=R-I,
    J=I+R+...+R^(g-1),            W=J 1,

where 1 is the all-ones vector. Then R^g=L I, Q J=J Q=D I,
and |det Q|=D. The additional hypothesis for the theorem is

    gcd(D, g W_0)=1.                                               (1)

Every fixed schedule satisfying these assumptions has the stated
O_p(X / log log log X) bound, without specifying a middle or
testing for palindromes.

For any fixed p and sufficiently large b, consecutive overflows
are impossible on a closed endpoint walk. The first takes the
endpoint sum to at most b. The second requires b-1 or b, forcing
a visit to sum one in at most one more step. From one the sum after
i ordinary steps is at most 2^(i+1)-1, so for b>2^(p+1) the
walk cannot close. This justifies using s_i>=1 for density questions.

At g=2 and odd p>=5, D=2^(p-2)-1 is odd and W_0=1+2^s for
one of the two gaps s. No odd prime dividing D can divide W_0.
Indeed raising 2^s=-1 to the odd power p-2 would give 1=-1.
Thus (1) always holds. Smaller odd p are excluded by the
[endpoint inequality](universal-exterior-growth.md) for b>=5.
At p=8 and g=3 we have D=31, prime, and 0<W_0<D. There are
only finitely many schedules at each fixed p.

The restrictions matter. At p=4 with two single ordinary steps,
W=(3,3) and D=3. At p=7 with gaps (2,1,1), g and D=15 share
a factor. The proof does not cover either case.

## 2. Why one residue can encode a vector

Congruence modulo Q^j means equality up to a vector in Q^j Z^g.
There are D^j classes by the determinant. Since R W=W+D 1,
each component of W is a unit modulo D by (1) and the cyclic
form of R. Also

    J^j = g^(j-1) J modulo D      (j>=1),

because R J=J modulo D. Consequently every coordinate of
Q^(-j) 1=J^j 1/D^j has exact denominator D^j. The class of
1 has order D^j, so the entire quotient is cyclic. In particular
on the grid Q^(-j) Z^g modulo Z^g, **each single coordinate**
distinguishes all D^j points. A vector generating the quotient
modulo Q generates every quotient modulo Q^j. Indeed, in the
cyclic coordinates its multiplier is coprime to D. Both R and
J act invertibly on these quotients since R=I and J=gI modulo Q.

All real coordinates of Q^(-1) 1 are in (0,1). Positivity is
immediate. The equations l_i x_i=1+x_(i+1) show that the
maximum is at most one, and equality would force all l_i=2.
We also need that Q^(-j) Z^g becomes dense with exponentially
decreasing spacing. To see this, rescale the coordinates by
positive constants so that R is conjugate to L^(1/g) times a
cyclic permutation. Such a scaling exists by the product defining
L. In the rescaled Euclidean norm,

    ||Q x|| >= (L^(1/g)-1) ||x||,

by the triangle inequality. The multiplier exceeds one by p>2g.
Thus any translate of Q^(-j) Z^g comes within O_p(rho^j) of
any prescribed point, with 0<rho<1, by rounding after applying Q^j.

## 3. Exact cuts, then real coordinates

Use the [deferred column equations](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths).
For the ordinary rows of group i pack the low and high carries as
integers t_i,h_i in [0,l_i), earliest bit most significant.
At the following overflow use low bit C_i and deferred offset Z_i.
Define U_i=Z_(i-1)+C_(i-1), indexed by the **receiving** group.
A hat moves any group-indexed vector forward by one position,
so (hat h)_(i+1)=h_i. The exterior cut has all entries zero.

For one layer denote the deeper cut by a plus sign. Let f_i be
the outgoing high overflow bit. Write q_i for the input sum at
the start of group i and u_i for the sum at its overflow. Set

    V_(i+1)=u_i-n C_(i,+).

The starting low and high digits of group i are respectively

    V_i-C_(i-1,+)+C_(i-1),      U_i-C_(i-1)+f_(i-1).

Thus -1<=V_i<=n+1. The ordinary rows give

    u_i=l_i q_i+t_i+h_(i,+)-b(t_(i,+)+h_i).

Substituting the sum of the two starting digits yields

    l_i V_i - V_(i+1)
      = n(t_(i,+)+h_i+C_(i,+)) - l_i U_i
        + t_(i,+)+h_i-t_i-h_(i,+) - l_i(f_(i-1)-C_(i-1,+)).        (2)

This identity allows unequal outgoing carries. At the exterior,
t_+=0 because every ordinary incoming low and outgoing high bit
is zero. Each f_i=1 and C_(i,+)=1. Otherwise u_i=n would send
digits n and one into an ordinary step, which must overflow.
Consequently V=U_+ and at the first inner cut

    A=Q U + hat h = n 1,         t=0.                              (3)

From now on use depth subscripts j for cuts, beginning at j=1.
For N further layers we will justify the following necessary rules.
Here x_1=Q^(-1) 1, and x_j always lies in the open unit cube.

    Q x_(j+1) = r_j - R x_j,          r_j = 2 hat h_j + hat C_(j+1),
    A_j = Q U_j + hat h_j,            t_(j+1)=h_j,
    A_(j+1) = n r_j - R U_j + 2 hat h_j - hat t_j.                 (4)

To see that unequal outgoing carries cannot disrupt these first
layers at a large base, take initially the provisional integer
vector r=hat t_+ + hat h + hat C_+ in (2). For any sequence
of integer r, the formal coordinates satisfy

    Q^j x_j = (-R)^(j-1) 1 modulo Z^g.

This follows from the recurrence and commutativity. By Section 2
every coordinate of x_j has exact denominator D^j. In (2) the
error V-n x_(j+1) is -Q^(-1)R times the preceding error plus
Q^(-1) times the carry correction. In maximum norm the first
multiplier has norm below two because Q^(-1)R=I+Q^(-1) and
the row sums of Q^(-1) are below one. For the additive error,
the ordinary terms are bounded componentwise by 2 Q 1, and
the high overflow terms by R 1. Applying the positive Q^(-1)
bounds their sum by four. The initial error in (3) is at most
one since 0<=hat h<=Q 1 componentwise. Induction therefore
bounds the error at depth j by 5·2^(j-1)-4.

Set c=max(1,max_i(l_i/2-2)). It suffices that

    n > D^(N+1) (5·2^N-4+c).                                      (4a)

Now the distance of each provisional n x_j from 0 and n exceeds
the error bound by more than c for 1<=j<=N+1. The digit bounds
on V force the open cube condition and keep every overflow sum
u_i farther than c from 0,n,2n. An unequal overflow would have u_i=n. After
the last unequal ordinary row of a group the sum is n. If
there is another ordinary row, it produces either two zeros
or two copies of n. Subsequent ordinary rows can at most double
the distance from this extreme and add two per step. There are
at most s_i-2 such steps, giving distance at most l_i/2-2 at
the overflow, again impossible.
Thus f=C_+, t_+=h and V=U_+, proving (4) inductively.
Any short accepting path could be continued by stable padding
loops, so the finite-depth test is necessary at arbitrary widths.

## 4. A process with mean one

For any actual x_j, the possible x_(j+1) under (4) with arbitrary
integer r_j are precisely D points in the open cube. They represent
one translate of the grid in Section 2. No point lies on a face,
by the exact denominators. Every one yields a legal symbol range,

    0<=r_(j,i+1)<2 l_i,

since l_i(x_(j+1,i)+x_(j,i))-x_(j+1,i+1) is an integer
strictly between -1 and 2 l_i. Each r_j determines hat h_j by
componentwise floor division by two.

Impose the one additional condition

    A_j = hat h_j modulo Q.                                        (5)

This determines U_j in (4). Retain the resulting symbolic paths
with multiplicity. Before choosing symbol j, a given path fixes
one residue of n modulo D^(j-1). If n increases by s D^(j-1)
then A_j increases by s times

    lambda_j = D^(j-1) Q x_j.

This follows directly from (3) and (4). The vector is integral,
and lambda_1=1. Its recurrence gives

    lambda_(j+1) = D^j r_j - R J lambda_j = -g lambda_j modulo Q.

Hence it generates the quotient modulo Q and every quotient
modulo Q^H. Each of the D possible symbols satisfies (5) for
exactly one next digit of n in radix D. In particular each
parameter prefix has mean child population equal to its own,
counting zeros and all multiplicities.

After at least H parameter digits, n modulo Q^H in the update
is fixed, since D^H I=Q^H J^H. For any one path, varying the
next H digits places A_j in **any** class modulo Q^H by the
generator property of lambda_j. We now study (4) and (5)
locally with this n fixed. Changing A by Q z keeps (5) and
changes the next A by -R z. This is invertible on the remaining
quotient. It follows that one step spends one digit of precision,
that every real path of H symbols selects one class of A modulo
Q^H, and that the maximum over A is independent of the starting t.
Indeed the effect of t in the first update can be canceled by
such a change of A.

## 5. The local maximum must increase

Keep n fixed. In the open cube use generic starting points x,
excluding the countably many hyperplanes on which any descendant
might hit a face. At depth j the full set of descendants y,
allowing all symbols, consists of the D^j points satisfying

    Q^j y = (-R)^j x modulo Z^g.                                   (6)

To prove this, the D children from any parent are distinct.
Two different parents cannot have a common child, since their
difference is a nonintegral grid displacement, which R preserves
as nonintegral. Counting now proves (6).

Let P_H be the maximum population over x and one class of A
modulo Q^H, with the starting t fixed. We have P_0=1. Maxima
are nondecreasing by averaging over A extensions. Put F=J R.
At step j a coordinate of a possible descendant can meet a face
exactly on one of the hyperplanes

    row_i(F^j) x = integer.                                        (7)

In fact the particular solution Q^(-j)(-R)^j x has i-th
coordinate equal to the left side times (-1)^j/D^j. By Section 2
the permitted translations run over the entire one-dimensional
grid in that coordinate, each exactly once. Thus exactly one
descendant modulo the integer lattice hits this face whenever
(7) holds for just that coordinate and no earlier boundary occurs.

Choose an open cell I of the hyperplanes through depth H within
the cube where a maximizing class attains P_H. Such a cell exists
because all symbols and tests are constant there. Choose one
of its H-step paths. As x varies in I, its final y varies over
a nonempty open set, because the linear part (-Q^(-1)R)^H is
invertible. Choose j so that some hyperplane

    row_i(F^j) y = integer

crosses the interior of this open set. This is possible because
F has strictly positive integer entries and the row norms grow
at least geometrically.

We may choose a crossing point where **nothing else changes**
in any of the maximizing paths or their descendants through
these j further steps. Here are the details.

* The rows for different pairs of depth and coordinate are
  never parallel. For equal depths this follows by invertibility.
  For unequal depths, right multiplication by the inverse of
  the smaller power of F would make a strictly positive row
  proportional to a coordinate row, impossible for g>=2.
* Within I another path at depth H differs from the chosen path
  by a constant nonintegral element of Q^(-H) Z^g. Applying
  F^j preserves that property by Section 2. Every coordinate
  of the result remains nonintegral. Thus even the parallel
  families at the same depth and coordinate for different
  paths have disjoint hyperplanes.
* For the chosen path, (6) gives exactly one point modulo
  Z^g on the specified face. Its earlier path is unique.
  All other relevant hyperplanes meet this one in sets of
  smaller dimension, or are disjoint. Only finitely many
  meet the bounded region at these depths.

As we cross the hyperplane, this one final coordinate wraps
from one to zero, reversing orientation if needed. The final
symbol changes by -Q e_i=e_i-l_i e_(i+1), where e_i is the
i-th coordinate vector. Its required hat h changes by

    delta e_i - (l_i/2) e_(i+1),       delta in {0,1}.

Twice this difference is congruent to (2 delta-1) e_i modulo Q.
It is nonzero in the quotient, since Q^(-1) e_i=J e_i/D has
nonintegral diagonal entry 1/D. Thus the two final symbols
require **different** extensions of (5). Precisely one path
changes at this crossing, and all its earlier choices agree.

If P_(H+j)=P_H then every extension of the maximizing class
through depth H+j would have population exactly P_H throughout
I, by the mean and upper bound. But the crossing gives an
extension with different populations just to its two sides.
This proves P_(H+j)>P_H. Only nearby generic points were used.

## 6. Uniform horizons and the counting bound

For completeness the horizon above can be chosen independently
of n and of the maximizing class. All constants below may depend
on p. The entries of F^h and the integer offsets of the hyperplanes
meeting the cube for h<=H are at most exp(O_p(H+1)) in magnitude.
Each open cell contains a ball of radius at least exp(-O_p(H+1)).
Indeed its closure is a full-dimensional bounded polytope.
Choose g+1 affinely independent vertices. By solving g integer
linear equations, each vertex has a common denominator at most
exp(O_p(H+1)), using the determinant expansion. Their barycenter
has the same type of bound and satisfies every defining inequality
strictly. Its distance from any defining hyperplane is bounded
below by the reciprocal denominator divided by the normal's norm.

The inverse linear part of the H-step map has norm at most
exp(O_p(H+1)) as well. Thus the image of the cell contains
another ball of radius at least exp(-O_p(H+1)). The crossing
in Section 5 requires just j<=C(H+1) further steps for a fixed
constant C. Since F has strictly positive integer entries, each
row sum grows by at least a factor g at each power. There is
therefore a fixed integer c>=2 such that

    H=c^K-1     implies     P_H>=K+1   for every n.

From any actual starting x, one can first steer into the
maximizing cell in at most c' H steps for another fixed integer
c' and H>=1. Indeed (6) gives a translate of the increasingly
dense grid of Section 2. Actual starting coordinates and their
descendants never meet the excluded faces. Every symbol path
can be attained by the corresponding parameter digits. The
next H digits realize the maximum there. The previously fixed
n modulo Q^H remains fixed during steering.

Choose N=floor(log X/(3 log(2D))) and let
K=floor(log_c((log_D N)/(4(c'+1)))) for sufficiently large X.
Put h=(c'+1)H. Among residues modulo D^N, at most 1/(K+1)
ever exceed population K, by grouping according to the first
such prefix and using the conditional mean in Section 4.
After the first H digits any positive population has an
extension of h more digits pushing it above K. Zero is absorbing.
Thus the surviving proportion at depth N is at most

    1/(K+1) + (1-D^(-h))^floor((N-H)/h).

Here h<=(log_D N)/4. The second term is o(1/K) and K has
order log log log X. The small bases excluded in Section 3
and one incomplete residue block cost O_p(X^(1/3)) altogether.
This proves the theorem.

## 7. A period-five residue test for every base

At period five and growth two we have n=961 k by the
[digit-sum condition](short-period-minima.md). The smallest
candidate is already large enough to rule out consecutive
overflows. Take gaps (2,1), so D=7, W=(3,5) and c=1.
For N=1 the right side of (4a) is only 343, below 961.
Thus the first population test applies to **every** candidate.

Here x_1=(3,5)/7 and A_1=n 1. The seven possible x_2 are
Q^(-1)(r-R x_1) in the open square. Their required h values
are floor(r/2) in receiving order. Testing (5) gives

| n modulo 7 | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Surviving symbols | 0 | 3 | 0 | 0 | 1 | 1 | 2 |

Since 961=2 modulo 7, the only possible k are **2,3,4,6
modulo 7**. A positive population is only a necessary test.

## 8. Reproduction and limits

The [finite checks](../scripts/verify_multiple_overflow_density.py)
compare the matrix process with direct digit equations for each
group. They also test the residue classes, face crossings and
unfiltered grids. The proof of density does not rely on these
samples. For the bounded period-five results, including the
least base, see [short-period minima](short-period-minima.md).
This argument gives no bound for unrestricted periods, multiple
growing blocks, or general Lychrel trajectories.

```sh
python3 -B scripts/verify_multiple_overflow_density.py
```
