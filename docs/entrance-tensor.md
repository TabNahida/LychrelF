# An exact and approximate rank separation for five-digit ancestors

**English** · [简体中文](entrance-tensor.zh-CN.md) · [Topic index](topics.md)

## The same set under two digit orders

Fix an even base $b=q2^m$ with $q$ odd and $m\ge1$. Take the
five-digit part of the [full inverse orbit](even-entrance.md)
of $`[1,0,b-1,b-2,b-1,0,0]_b`$. The middle digit is always $b-1$.
Let $T(u,v,w,z)$ be the indicator for $`[u,v,b-1,w,z]_b`$, where
$`1\le u<b`$ and $`0\le v,w,z<b`$. A one means
```math
u+z=t-1,\qquad v+w=2b-1-t,\qquad t\in J_b,
\qquad J_b=\{q2^i:0\le i\le m,\ q2^i\ge2\}.
```
There are $F_b=(4b^2-q^2)/3-2b+q$ ones. In power-of-two bases
all these integers are Lychrel. In other even bases the indicator
records a hitting property, independently of palindrome avoidance.

Compare two matrix flattenings. The **natural** cut uses rows
$(u,v)$ and columns $(w,z)$. The **paired** cut uses rows $(u,z)$
and columns $(v,w)$. Let $R_{1/2}$ denote the least real matrix
rank attaining relative Frobenius error at most $1/2$.

| Cut | Exact rank over every field | $R_{1/2}$ over the reals |
| --- | ---: | ---: |
| Natural | $b(b-1)$ | at least $b^2/2$ |
| Paired | $`m+\mathbf 1_{q>1}`$ | 1 |

For $b=2^m$ the minimum natural rank divided by $b^2$ at this error
converges to a constant **between 0.512792 and 0.512794**. The
bounds concern the full indicator with its usual unweighted norm.
They do not give a lower bound on general Lychrel search time.

| $b$ | Ones | Exact natural | Exact paired | Natural at half error |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 2 | 1 | 2 |
| 4 | 14 | 12 | 2 | 8 |
| 6 | 36 | 30 | 2 | 18 |
| 8 | 70 | 56 | 3 | 32 |
| 10 | 110 | 90 | 2 | 51 |
| 16 | 310 | 240 | 4 | 128 |
| 256 | 86,870 | 65,280 | 8 | 33,557 |
| 1,048,576 | 1,466,013,406,550 | 1,099,510,579,200 | 20 | 563,821,840,837 |

## 1. Exact ranks

Each $t$ gives a rectangle with $t-1$ rows and $t$ columns in the
paired cut. The row sets are disjoint and so are the column sets.
The resulting all-ones blocks each have rank one over every field.
The rows $(1,t-2)$ and columns $(b-1,b-t)$ give an identity
submatrix. Keeping only the block $t=b$ preserves $b(b-1)$ of
the $F_b$ ones. This is at least $3F_b/4$, so rank one suffices
at half relative error. Rank zero has relative error one.

In the natural cut, drop the identically zero columns $z=b-1$.
Label the remaining columns by $(x,y)=(b-1-z,b-1-w)$, so both
axes run over $`1\le x<b,\ 0\le y<b`$. Write $M_b$ for this square
matrix and $d_b=b(b-1)$. Membership is equivalent to
```math
x=u+b-t,\qquad y=v-(b-t),\qquad t\in J_b.
```
The level $t=b$ gives the identity. Every other level has
$t\le b/2$, so off-diagonal entries lie strictly above the diagonal
in lexicographic order. Thus $\det M_b=1$. The entire off-diagonal
part has square zero, since two such shifts would move $u$ by at
least $b$. In particular $`M_b^{-1}=2I-M_b`$ over every field.

Let $h=b/2$. Off-diagonal rows satisfy $`1\le u<h,\ h\le v<b`$,
and off-diagonal columns satisfy $`h<x<b,\ 0\le y<h`$.
Relabel the rows by $(u,v-h)$ and columns by $(x-h,y)$. The
remaining entries use exactly $J_h$. Define $`M_q=I_{d_q}`$ at the
odd terminal base, including the empty matrix for $q=1$. This use
of an odd base describes the submatrix algebraically. It makes no
claim about the full inverse orbit in odd bases.

Ordering the two disjoint ranges first gives
```math
M_b\ \simeq\;
\begin{pmatrix} I_{d_h}&M_h\\0&I_{d_h}\end{pmatrix}
       \oplus I_{b^2/2}. \qquad\text{(1)}
```
Here and below $\simeq$ allows independent permutations of rows
and columns. This identity also gives a second proof of full rank.

## 2. The binomial tree inside the matrix

Put $`T_0=[1]`$ and
```math
T_{j+1}=\begin{pmatrix}T_j&I\\ I&0\end{pmatrix}.
```
Interchanging the first two column blocks in (1) makes the larger
block $`\left(\begin{smallmatrix}M_h&I\\I&0\end{smallmatrix}\right)`$.
Each row and column permutation of $M_h$ can be matched on the other
side of the two identity blocks. Induction therefore gives
```math
M_b\simeq\bigoplus_{j=0}^{m-1}
    T_j^{\oplus\, b^2/(2\cdot4^j)}
           \ \oplus\ T_m^{\oplus\, q(q-1)}. \qquad\text{(2)}
```
These are the same looped binomial trees that occur in the
[carry-window enumeration](power-of-two-preimages.md#4-a-tree-with-a-carried-binary-word).
Here the entire direct sum is identified. In particular the operator
norm for $b=2^m$ is $\rho_{m-1}$, where $\rho_0=1$ and
$`\rho_{j+1}-1/\rho_{j+1}=\rho_j`$.

Let $S_j$ be the multiset of squared singular values of $T_j$.
Start with $`S_0=\{1\}`$. Each $x\in S_j$ gives two children
```math
f_\pm(x)=\frac{x+2\pm\sqrt{x^2+4x}}{2},\qquad f_- f_+=1. \qquad\text{(3)}
```
Indeed the block extension on an eigenvector with eigenvalue
$\lambda$ acts by $`\left(\begin{smallmatrix}\lambda&1\\1&0\end{smallmatrix}\right)`$.
Squaring its two eigenvalues gives (3) for $x=\lambda^2$.
The two children lie on opposite sides of one, with no equality.
Thus each $S_j$ and the whole spectrum are closed under reciprocals.
Also $`\sum_{x\in S_j}x=2^{j+1}-1`$. If $G_b$ is the sum of
fourth powers of singular values of $M_b$, then
```math
G_b=F_b+4\sum_{i=1}^m F_{b/2^i}.
```
This follows by summing $`f_+^2+f_-^2=x^2+4x+2`$ through (1).
For powers of two $G_b=(28b^2-90b+62+24m)/9$.

## 3. The optimal half-error rank

For a rank-$`r`$ approximation project onto its column space. This
orthogonal projection already minimizes error within that space.
The retained squared norm is a weighted sum of squared singular
values with weights between zero and one and sum at most $r$,
given by the projected squared lengths of orthonormal left singular
vectors. It is maximized by keeping the largest $r$ values. At
relative error $1/2$ the required retained mass is $3F_b/4$.

Let $A$ denote the sum of squared singular values strictly below
one, and put $r=d_h$. There are $r$ values above one, $r$ below,
and $b^2/2$ equal to one. We can drop all the small values since
$A\le r\le F_b/4$. We cannot discard the entire unit block since
$`F_b/4<b^2/2`$. Consequently
```math
R_{1/2}=\left\lceil d_b-r-F_b/4+A\right\rceil
       =\left\lceil (5b^2+q^2-3q)/12+A\right\rceil. \qquad\text{(4)}
```

A useful bound requires no numerical spectral estimates. Put
$`c=f_-(1)=(3-\sqrt5)/2>3/8`$. For a reciprocal pair $x,1/x$ set
$u=f_-(x)$, $v=f_-(1/x)$, $p=\sqrt{uv}$. Equation (3) gives
$(1-u)(1-v)=p$, hence $u+v=1+p^2-p$. Since $u+v\ge2p$ and
$`0<p<1`$, it follows that $`p\le c<1/2`$. Therefore $u+v\ge2c$.
An unpaired unit contributes exactly $c$. Pairing the spectrum of
$M_h$ proves $`A\ge c\,h(h-1)`$.

Use $q^2-3q\ge-2$. For $h\ge2$ the expression inside the final
ceiling in (4) exceeds
```math
\frac{b^2}{2}+\frac{h^2-9h-4}{24}\ \ge\ \frac{b^2}{2}-1,
```
where the last inequality follows from $(h-4)(h-5)\ge0$ for
integer $h$. Taking ceilings proves $R_{1/2}\ge b^2/2$. At $b=2$
the two unit values give the same conclusion directly.

## 4. A certified limiting constant

For $b=2^m$ put $`a_j=\sum_{x\in S_j,\ x<1}x`$. Using (2) in (4),
```math
\lim_{m\to\infty}\frac{R_{1/2}}{4^m}
      =\frac5{12}+\sum_{j=1}^\infty \frac{a_j}{2\cdot4^j}.
```
There are $2^{j-1}$ sub-unit values at level $j\ge1$, so the tail
starting at $m$ is below $2^{-m-1}$. At $m=20$ the retained sum
and this tail give the rational enclosure in the
[verification report](../results/entrance_tensor.json).
The fourth-moment formula or a largest-singular-value bound alone
would give a weaker approximation result.

## 5. Reproduction and scope of the proofs

~~~sh
python3 -B scripts/verify_entrance_tensor.py
~~~

The [C++20 program](../scripts/entrance_tensor.cpp) constructs the
literal bipartite incidence graph through base 512 in the listed
examples. In each connected component, removing a private leaf
from every vertex of its core eventually gives a single edge. This
recognizes the bipartite graph of $T_j$ directly and counts the
components. The squared Gram trace is the sum of squared degrees
minus the edge count because a tree has no four-cycle. For the
spectral calculation, C++ uses GMP integer square roots with 96
fractional bits and encloses the smaller child by reciprocation.
The [Python verifier](../scripts/verify_entrance_tensor.py) uses 112
fractional bits, bounding the smaller root directly by subtraction.
The two enclosures must overlap and both endpoints must give the
same integer rank. For even bases through ten, ordinary integer
reverse-and-add provides a separate matrix whose ranks are checked
by binary elimination.

The [Lean file](../formal/EntranceTensor.lean) connects ordinary
hitting to the indicator, gives the paired factorization and
identity submatrix, enumerates all allowed levels, proves the
half-size block rule and proves row independence for the natural
cut. The permutation decomposition, real singular-value arguments,
approximation bounds and limiting constant are mathematical and
computational results outside the Lean export.
