# All ten balanced cuts of the six-digit ancestor tensor

**English** · [简体中文](six-cuts.zh-CN.md) · [Topic index](topics.md)

Use the [six-digit table](six-ancestors.md) to define the
zero-one tensor of membership in $E_b$ on words
$`[u,v,w,p,q,r]_b`$ with $`1\le u<b`$. The other five digits range
from 0 to $b-1$. The three sums are
$`\alpha=u+r,\ \beta=v+q,\ \gamma=w+p`$.
A cut reshapes the same entries into a matrix. It specifies which
three digits index rows and which three index columns.

The natural cut $(u,v,w)\mid(p,q,r)$ has rank at least
$R=b(b-1)^2$. The cut $(u,v,q)\mid(w,p,r)$ has **minimum
balanced rank** between $b-1$ and $5(b-1)/2$. Both conclusions
hold over every field. For real approximations at relative
Frobenius error $1/2$, the corresponding orders are still
$\Theta(b^3)$ and $\Theta(b)$.

| Base | Ones | Natural N | Paired P | Paired Q | Middle M | Inner I |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 2 | 1 | 1 | 2 | 1 |
| 3 | 19 | 15 | 3 | 4 | 6 | 4 |
| 5 | 146 | 89 | 8 | 8 | 14 | 12 |
| 9 | 1,024 | 592 | 17 | 18 | 29 | 28 |
| 11 | 1,761 | 1,122 | 16 | 16 | 33 | 29 |
| 31 | 44,950 | 28,024 | 45 | 46 | 155 | 60 |
| 32 | 30,752 | 30,752 | 31 | 31 | 32 | 31 |
| 33 | 57,084 | 33,850 | 78 | 79 | 115 | 120 |
| 65 | 445,356 | 266,354 | 158 | 159 | 228 | 241 |

These are ranks of a specific arithmetic tensor. The calculations
give no general lower bound on algorithms for reverse-and-add.

## Five types and their exact ranks

The ten unoriented cuts fall into five types by reversing the
members of either nonleading digit pair and by transposition.

| Type | Row digit sets containing $u$ | Pairs split |
| --- | --- | --- |
| N | $uvw,uvp,uwq,upq$ | All three |
| P | $uvq$ | Outer, $u$ grouped with the middle pair |
| Q | $uwp$ | Outer, $u$ grouped with the inner pair |
| M | $uvr,uqr$ | Middle |
| I | $uwr,upr$ | Inner |

For even $b$ only the root is present. The tensor is a product
of three pair indicators. Its ranks $(N,P,Q,M,I)$ are
$(R,b-1,b-1,b,b-1)$.

For odd $b=2d+1$ use $`[P]`$ for a zero-one truth value.
If $d$ is odd, set $k=\nu_2(b+1)$, $y=((b+1)/2^k-1)/2$
and $`a=k-[y=0]`$, the number of A rows. Then
```math
\begin{aligned}
 N &= R+ab,\\
 P &= 3d+y,\qquad Q=P+1-[y=1],\\
 M &= (1+a)b+(d+1)[y>1],\\
 I &= b+2d-\max(1,2y)+(b-y)[y>0].
\end{aligned}
```
If $d$ is even, set $k=\nu_2(b-1)$, $t=(b-1)/2^k$,
$y=(t-1)/2$. Then
```math
\begin{aligned}
 N &= R+b+3d/2+1,\\
 P &= 3d+2(d-t)+y-[b=9],\qquad Q=P+1-[b=5],\\
 M &= 2b+3(d-t)+k-1+(2d-2y-1)[y>0],\\
 I &= 2b+d+5(d/2-t)+k-2+(3y+2)[y>0].
\end{aligned}
```

### Natural cut

Use the rows with $w\le b-2$ and columns with $r\ge1,p\le b-2$.
Relabel the columns by $(b-r,b-1-q,b-2-p)$. This gives an
$R$-by-$`R`$ square minor of the form $I_R+U$. The root supplies
the identity and every other entry has $`2u<b<2(b-r)`$.
Thus $U^2=0$ and the minor has determinant one.

In the full matrix write the extra column block as $B$, the extra
row block as $C$ and their intersection as $D$. The active rows
of $B$ have $`2u<b`$. The active relabeled columns of $C$ have
$`2(b-r)>b`$. Consequently $C(I_R-U)B=0$, so elimination leaves
$D$ unchanged. Its rows have $w=b-1$. Its column condition
$p=b-1$ would force the impossible $\gamma=2b-2$. With $r=0$
we must have a nonroot row with $\gamma\ge b-1$. This leaves
all A rows plus the first E row when $d$ is even.

On such a row $u=\alpha$ and $p=\gamma-(b-1)$ are fixed. Distinct
contributing rows have distinct $u$ and distinct $p$. What remains
is a partial permutation $v+q=\beta$. Each A contributes $b$
and the E row contributes $3d/2+1$. This proves the N formula.

### Paired cuts

For a pair kept together, combine all splittings of the same sum
by deleting identical rows or columns. This preserves rank. The
compressed matrix has a partial permutation for each admissible
triple. In P take rows $(\beta,u)$ and columns $(\gamma,r)$.
For Q use the transpose orientation with rows $(\beta,r)$ and
columns $(\gamma,u)$.

First consider distinct $\gamma$ values. A column then has
at most one nonzero since the remaining digit is forced by
$\alpha$. The rank is the number of active rows. R and A share
$\beta=2d$ and cover $b-1$ values of $u$ in P and all $b$
values of $r$ in Q. The B rows together add $d$. C adds $y$.
On the other branch D and E together add
$2\sum_{i=1}^{k-1} d/2^i=2(d-t)$ and F adds $y$.

The following coincidences are the only exceptions to distinct
$\gamma$ values.

* For $d$ odd, C coincides with R when $y=1$. If C is present,
  the last A and B have first sum $2y$, separating C from B.
  The A values exceed all others.
* For $d$ even, D at $i=1$ coincides with R only at $b=5$.
  D at $i=2$ coincides with B only at $b=9$. Indeed equality with
  B requires $(2^i-3)x=1$ for D or $(2^i-5)x=1$ for E.
  D and E cannot coincide with each other since their ratio
  at the same scale is $3/5$. The first E lies above R and
  below A, and the remaining E values lie below R.
  If F is present its value $(3t-1)/2$ lies below B and
  below the last D and E.

In the R coincidences the new group has $\alpha=1$.
It uses $r=0$, outside the R support, and gives a further pivot
in P. In Q its single row duplicates the R row at $r=b-1$.
For $b=9$ the shared D and B column makes one pair of rows
identical in each orientation. These are the subtractions in P and Q.

### Middle and inner cuts

In M use rows $(\alpha,v)$ and columns $(\gamma,q)$.
R contributes $b$. For each A, all $b$ rows are active and
B has the same $\alpha$. Keeping just the A columns already
provides the pivots. C adds $d+1$ unless $y=1$, when its
columns are covered by R. D and E at a given $x$ occupy the
same outer group. E supplies all $3x+1$ pivots, so the two D
coincidences have no effect here. F adds $2d-2y-1$.

In I use rows $(\alpha,w)$ and columns $(\beta,p)$.
For each A,B pair the two ranges of $w$ are complementary,
starting at $2d-x$ for A and ending at $2d-1-x$ for B.
Hence for R,A,B one can count active columns. A extends the
root range of $p$ to all $b$ digits. B contributes $2d-\min x$.
C adds $b-y$. On the even-$`d`$ branch $\min x=d$ for B.
For the D,E groups the $\beta$ values are distinct from one
another and from the other groups. Count active rows within each
group. At $x=d/2$ the D and E ranges cover all $b$ rows.
At later indices E supplies $5x+1$ pivots, and F adds $3y+2$.
This yields I.

### Optimal order

The formulas give $Q\ge P$. For odd $d$, $y\le d/4$,
$P=3d+y$ and $M,I\ge4d$. For even $d$, $P\le5d$,
$I\ge 2b+d$, and $M-P\ge 2b-3d+(d-t)-y\ge0$.
In both cases $`N\ge R>P`$. Thus P minimizes the balanced rank.

For an exact tensor train, the smallest possible maximum bond
dimension over digit permutations is P for odd bases and $b$
for even bases. Indeed a bond dimension bounds the corresponding
matrix rank. Conversely, successive rank factorizations attain
the prefix ranks since a full-column-rank left factor is
injective, also after tensoring with an identity. In odd bases
use the order $v,q,u,r,w,p$. The central cut gives P, the
two- and four-digit cuts have rank bounded by the number of
possible $\beta$ and $\gamma$ values, and single digits cost
at most $b$. All these bounds are at most P. For the pair counts
use $2k+2\le3d$ for $d\ge2$ and check base three directly.
In even bases keep each pair together. Some cut must separate
$v,q$, and the root product forces rank at least $b$ on that cut.

## Allowing relative Frobenius error one half

Write $S$ for the total six-digit mass, the squared Frobenius
norm. Let $S_2$ count just depths one and two, with
$`S_2=R+Q_6(d)`$ in odd bases. Here
$`Q_6(x)=x[(d+1)x+2d^2+2d+1]`$ is the combined A and B mass.
Two estimates hold uniformly,
```math
S\le2R,\qquad 3S\le4S_2.
```

They are immediate for even bases. For $d$ odd, the mass beyond
depth two is at most
```math
\sum_{i\ge1} Q_6(d/2^i)=(7d^3+7d^2+3d)/3 .
```
Indeed $x_i\le d/2^i$, and C fits under $Q_6(y)$ at $y\le d/2^k$.
For $d$ even, the D,E contributions beyond depth two sum to at
most $9d^3/4+23d^2/6+2d$ by the geometric series in the
[six-digit mass table](six-ancestors.md#counting-integers).
F adds at most $3d^3/8$ since $t\le d/2$ and
$y(3y+2)\le3t^2/4$. Each bound is at most
$S_2/3=(11d^3+7d^2+d)/3$ for $d\ge4$.
For $d=1,2,3$ use the table directly. Finally $Q_6(d)\le R/2$
for $d\ge2$, and the base-three mass is 19 with $R=12$.

For a real rank-$`r`$ approximation, any identity block of size
$m$ costs squared error at least $m-r$, by projection onto
the approximating column space. In N, split the pivot minor
into two disjoint diagonal blocks at first coordinate
$\lfloor b/2\rfloor$. Both are identities and their sizes sum
to $R$. The allowed error is $S/4$, so
```math
r\ge (4R-S)/8\ge R/4.
```

For P and Q, restrict the full digit matrix to
$\beta=b-1,\gamma=b-2$. For M and I restrict to $\alpha=b$.
These are submatrices retaining precisely the entire root.
Each is a partial permutation of equal all-ones rectangles.
There are $m\ge b-1$ nonzero singular values, all with square
$R/m$. Thus
```math
r\ge m(1-S/(4R))\ge(b-1)/2 .
```
Conversely, keep the entries up to depth two and zero the rest.
The discarded mass is at most $S/4$. In P and Q at most two
$\beta$ values remain, in M and I at most two $\alpha$ values
remain. Hence rank $2b$ suffices for every paired cut. Together
with the trivial dimension upper bound on N this proves the
two orders at the stated error. These are matrix approximation
bounds for individual cuts.

## Verification scope

[SixDigits.lean](../formal/SixDigits.lean) proves six-digit
membership and the rank witnesses. `full_axis` lists the $R$
distinct indices. `natural_cut` and `independent` certify that
any nonempty selection of those rows has a column supported
on just one of them within the selection. `paired_minor` isolates
a permutation of size $b-1$. `tag_bound` and `paired_factor` give
a factorization by at most $5(b-1)/2$ row types. The linear
algebra from these witnesses, all exact formulas beyond them,
the order optimization and the real error estimates are derived
here outside Lean.

The [native check](../scripts/six_cuts.cpp) constructs the matrices
from all possible sums followed by integer reversal and ordinary
digit splittings. It removes zero and identical lines and uses
only pivots in lines with a single one. If any edges remain,
it fails instead of estimating rank. This certifies exact ranks
over every field in the [550 computed cases](../results/six_cuts.json).
The [Python check](../scripts/verify_six_cuts.py) also uses independent
binary elimination on literal integer ancestors for bases 2 through
9. Larger `formula_examples` just evaluate the formulas.

~~~sh
python3 -B scripts/verify_six_cuts.py
~~~

For other tensors see [the five-digit even-base calculation](entrance-tensor.md)
and [orbit codes](orbit-tensor.md).
