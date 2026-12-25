# The base-26 core map and its outer carry constraints

This note derives a fixed-width core map from David Seal's published
base-26 reverse-and-add family, as transcribed in
[`results/known_examples.json`](../results/known_examples.json). The outer
blocks and the evolving core obey separate exact equations. This separation
provides an exhaustive bounded outer-block search and a rigorous obstruction
to applying this particular architecture in base ten.

The known base-26 family is not new. No novelty claim is made for the
algebraic reformulation or the additional bounded search results. A compatible
outer shell does not by itself prove a Lychrel number: an infinite core orbit
and exclusion of palindromes are separate obligations.

## 1. Extracting the four phases

Use the alphabet `0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ`, so `P=25`,
`N=23`, and `L=21`. Set

```text
U = 1N5ELA6C       V = D59ME5N
P = P2KB4FJD       Q = CJG5AK2O
```

Here the symbol $P$ for the whole outer word is distinguished from the
single base-26 digit `P`. The widths are $`|U|=|P|=|Q|=8`$, $`|V|=7`$.
Writing $M=25$ for the maximum digit, the stored phases are

```math
\begin{aligned}
A_k&=U\,M^k\,(6E7)\,0^k\,V,\\
H_k&=P\,0^{k-1}\,(6KL6)\,M^{k-1}\,Q,\\
C_k&=U\,M^k\,(DGFD)\,0^k\,V,\\
J_k&=P\,0^{k-1}\,(D373C)\,M^{k-1}\,Q.
\end{aligned}
```

The catalogue uses $k=3+m$, $m\ge0$, and the fourth transition is
$`J_k\to A_{k+1}`$. The calculations below prove these word transitions
already for $k\ge1$. Empty repeated blocks at $k=1$ are allowed in words;
the stored canonical affine-run schema may need a larger parameter origin.

## 2. A general-base separation of shell and core

For a general base $b\ge2$, let $M=b-1$, and fix words $U,V$ with widths
$a,a-1$. Their values are $u,v$, and reversals always retain the specified
width. Put

```math
C=b^{a-1},\quad D=b^a=bC,\quad q=b^k,\quad B=b^\ell.
```

A core $W$ has width $\ell$ and value $w$; let
$r=\operatorname{rev}_{b,\ell}(w)$. Define

```math
A_k(W)=U\,M^k\,W\,0^k\,V.
```

Concatenation and reversal give, respectively,

```math
\begin{aligned}
A_k(W)&=(u+1)BCq^2+(w-B)Cq+v,\\
R_b(A_k(W))&=\operatorname{rev}_{b,a-1}(v)BDq^2
                    +(r+1)Dq+\operatorname{rev}_{b,a}(u)-D.
\end{aligned}
```

The constant $-D$ comes from the reversed maximum-digit run and must not
be omitted. Introduce outer values

```math
p=u+1+b\operatorname{rev}_{b,a-1}(v),\qquad
t=v+\operatorname{rev}_{b,a}(u).
```

Require that $p$ is a canonical width-$`a`$ word and $`0\le t<D`$. Let $P,Q$
be their width-$`a`$ words. Define the central value

```math
z=w-B+br+b-1.
```

If $`0\le z<bB`$, let $Z$ be its width-$`(\ell+1)`$ word. Then the first
sum is exactly

```math
H_k(W)=P\,0^{k-1}\,Z\,M^{k-1}\,Q,
```

because

```math
H_k(W)=pBCq^2+(z+1)Cq+t-D.
```

The reversal of this full word is

```math
R_b(H_k(W))=
  (\operatorname{rev}_{b,a}(t)+1)BCq^2
 +(\operatorname{rev}_{b,\ell+1}(z)-bB)Cq
 +\operatorname{rev}_{b,a}(p).
```

Suppose the outer words satisfy two further equations:

```math
\boxed{
\begin{aligned}
p+\operatorname{rev}_{b,a}(t)+1&=b(u+1),\\
\operatorname{rev}_{b,a}(p)+\operatorname{rev}_{b,a}(u)&=D.
\end{aligned}}
```

The constant term of $H+R(H)$ is then $v$, and its leading coefficient
is $(u+1)bBC$. Thus the exact two-step core map is

```math
\boxed{
\begin{aligned}
z&=w-b^\ell+b\operatorname{rev}_{b,\ell}(w)+b-1,\\
F_{b,\ell}(w)&=z+1+\operatorname{rev}_{b,\ell+1}(z).
\end{aligned}}
```

When $z$ and $F_{b,\ell}(w)$ both fit width $\ell+1$,

```math
T_b^2(A_k(W))=A_k(W'),
```

where $W'$ is the width-$`(\ell+1)`$ word of the image. Neither leading
zeros nor terminal zeros of a core may be discarded. Both are internal
digits in the full numeral.

### Closure and nonpalindromicity are separate requirements

If two successive map applications are defined and

```math
F_{b,\ell+1}(F_{b,\ell}(w))=b((b-1)B+w),
```

the final width-$`(\ell+2)`$ core is $MW0$. Consequently

```math
A_k(MW0)=A_{k+1}(W),\qquad
T_b^4(A_k(W))=A_{k+1}(W).
```

For the base-26 outer words, all $A$ phases start with `1` and end with
`N`, while all $H$ phases start with `P` and end with `O`. These endpoint
inequalities exclude palindromes for every core and parameter in the
stated domains. They complete the infinite-step argument once core closure
has been proved. Arbitrary other outer words need their own nonpalindrome
check; the outer equations alone are arithmetic identities.

## 3. Exact evaluation for the published core

The four outer values are

| Word | Decimal value |
| --- | --- |
| $U$ | 15,203,053,592 |
| $V$ | 4,079,821,041 |
| $P$ | 201,655,821,159 |
| $Q$ | 102,443,698,108 |

Here $D=26^8=208,827,064,576$. Direct fixed-width reversal verifies

```math
\begin{aligned}
u+1+26\operatorname{rev}_{26,7}(v)&=201655821159=p,\\
v+\operatorname{rev}_{26,8}(u)&=102443698108=t,\\
p+\operatorname{rev}_{26,8}(t)+1&=395279393418=26(u+1),\\
\operatorname{rev}_{26,8}(p)+\operatorname{rev}_{26,8}(u)&=208827064576=D.
\end{aligned}
```

The core calculation is small despite the large outer values:

| Input core | Width | Value $w$ | Reversal $r$ | Central $Z$ | Image $W'$ |
| --- | --- | --- | --- | --- | --- |
| `6E7` | 3 | 4,427 | 5,102 | `6KL6` | `DGFD` |
| `DGFD` | 4 | 239,707 | 239,057 | `D373C` | `P6E70` |

For the first row, $z=119528$ and
$F_{26,3}(4427)=239707$. For the second row, $z=5998238$ and the
image is the word `P6E70`, exactly $MW0$. Section 2 therefore supplies
all four transitions and the proof for arbitrary $k\ge1$.

There is also a shorter *entry core*, with the same eventual tail:

```math
2\longmapsto34\longmapsto6E7
```

under the two-step core map. The corresponding odd-phase central words
are `21` and `373`. Thus

```math
A_k(2)\to H_k(2)\to A_k(34)\to H_k(34)\to A_k(6E7).
```

Every phase has the same unequal endpoint witnesses, so $A_k(2)$ is
also Lychrel for $k\ge1$. This shortens the displayed starting word by
two digits at a fixed $k$; it does not produce a distinct eventual family
or establish global minimality.

## 4. Reducing outer search to binary carry words

Searching arbitrary outer words costs roughly $b^a$. The equations above
reduce this to $2^{a-1}$ candidates for each base and width.

Because $u$ has a nonzero leading digit, the last digit of
$\operatorname{rev}_{b,a}(u)$ is nonzero. Subtracting that reversal from
$D$ has no cascading borrow at its final position. Reversing the result
therefore gives

```math
p=D+C-1-u.
```

Combining this with the definition of $p$ yields

```math
2u+b\operatorname{rev}_{b,a-1}(v)=D+C-2.
```

In particular,

```math
2(u+1)\equiv0\pmod b.
```

For an even base, the last digit of $u$ must be $b/2-1$ or $b-1$.
For an odd base it must be $b-1$. These are necessary restrictions, not
sufficient outer constructions.

Now consider the ordinary width-$`a`$ addition

```math
t=v+\operatorname{rev}_{b,a}(u).
```

Let $`d_0=0,d_1,\ldots,d_a=0`$ be its carries, counted from the least
significant column. Each $d_j$ is zero or one; the last is zero because
$`t<D`$. Define

```math
\delta=\sum_{j=1}^{a-1}d_jb^{a-1-j}.
```

Reversing each output column changes the carry contribution by

```math
\sum_{j=1}^{a-1}d_j(b^{a-1-j}-b^{a+1-j})
=-(b^2-1)\delta.
```

Thus reversal of this addition is exactly

```math
\operatorname{rev}_{b,a}(t)
=b\operatorname{rev}_{b,a-1}(v)+u-(b^2-1)\delta.
```

Substitute this into $p+\operatorname{rev}(t)+1=b(u+1)$ and use
$2u+b\operatorname{rev}(v)=D+C-2$. Collecting terms gives

```math
\boxed{(b+2)(u+1)=2(D+C)-(b^2-1)\delta.}
```

For every binary word $`(d_1,\ldots,d_{a-1})`$, this equation proposes at
most one $u$. A complete enumeration at that width is therefore:

1. Compute $\delta$ and the proposed $u$; reject a nonintegral quotient
   or a noncanonical width-$`a`$ value.
2. Set $p=D+C-1-u$ and
   $v=\operatorname{rev}_{b,a-1}((p-u-1)/b)$, requiring exact division
   and the stated width.
3. Set $t=v+\operatorname{rev}_{b,a}(u)$, require $p,t$ to fit their
   specified widths, and check all original outer equations exactly.
4. Recompute the carries of that addition and require the proposed carry
   word to agree.

Necessity of the displayed identity proves that no shell satisfying these
outer equations can be missed at a searched width. The final direct checks
prevent an arbitrary binary word from being mistaken for a realizable
carry sequence.

## 5. A universal obstruction for this architecture

Digit reversal preserves residues modulo $b-1$, even with fixed leading
zeros. Reduce the outer equations modulo $b-1$. From
$p+u=D+C-1$ one obtains

```math
p+u\equiv1.
```

From $p=u+1+b\operatorname{rev}(v)$ one obtains

```math
2u+v\equiv0.
```

Finally, $t=v+\operatorname{rev}(u)$ and
$p+\operatorname{rev}(t)+1=b(u+1)$ imply

```math
p+v\equiv0,\qquad v\equiv u-1.
```

Combining these congruences proves

```math
\boxed{3u\equiv1\pmod{b-1}.}
```

Therefore **no outer shell of this precise type exists whenever
$b\equiv1\pmod3$**, at any width. In particular, this rules out base ten
for this two-step shell architecture. It does not rule out decimal
Lychrel numbers, other outer shapes, more phases, different run offsets,
or other repeat-block constructions.

## 6. Bounded enumeration results and representation padding

[`scripts/base26_core_outer.py`](../scripts/base26_core_outer.py) implements
Section 4 without importing the symbolic-orbit inference engine. The
following commands reproduce the saved results:

```bash
python3 scripts/base26_core_outer.py \
  --min-base 2 --max-base 36 --max-width 12 \
  --output results/base26_core_outer_boundaries.json
python3 scripts/base26_core_outer.py \
  --min-base 26 --max-base 26 --max-width 16 \
  --output results/base26_core_outer_width16.json
```

The first run checks 143,290 carry words. The only bases with accepted
outer shells in that finite domain are:

| Base | Shortest accepted prefix width | $U$ | $V$ | $P$ | $Q$ |
| --- | --- | --- | --- | --- | --- |
| 2 | 2 | `10` | `0` | `11` | `01` |
| 14 | 7 | `1B54536` | `73535B` | `D2898A7` | `6A8992C` |
| 20 | 4 | `1H59` | `95H` | `J2EA` | `9F2I` |
| 24 | 7 | `1L5CL6B` | `B5MC5L` | `N2IB2HC` | `BI3AI2M` |
| 26 | 8 | `1N5ELA6C` | `D59ME5N` | `P2KB4FJD` | `CJG5AK2O` |

There are 37 accepted records when all searched widths are retained.
These are outer-shell identities; the table does not assert core closure
or a Lychrel construction in bases 14, 20, or 24. In base two, the
$A$-shell is the one in the binary core note because $V$ is a fixed zero.
Its $H$ nonpalindrome witness uses the second and penultimate digits,
not the endpoints.

The separate base-26 search checks 65,534 carry words through width 16.
There are no accepted outer shells at widths 2 through 7, and exactly one
at each width 8 through 16. The width-eight carry word is `0101100`.
Each longer accepted record in this range is just

```math
(U M^j,\;0^jV,\;P0^j,\;M^jQ),\qquad j=a-8.
```

This padding does not change the family: its $A_k(W)$ equals the original
$A_{k+j}(W)$. It is not a new independent outer parameter.
Consequently the published width-eight outer block is shortest within
these exact outer equations. A width-one prefix cannot be an exception:
then $V$ is empty, $p=u+1$, $t=u$, and
$2(u+1)=b(u+1)$ forces $b=2$, where no canonical one-digit $p$ fits.
This minimal-width statement concerns the restricted architecture, not
all base-26 Lychrel numbers or all known constructions.

Independent finite verification is saved in
[`results/base26_core_validation.json`](../results/base26_core_validation.json).
The digit engine confirms all eight displayed entry-and-cycle transitions
at $k=1,2,3,7$. A separate direct enumeration of 10,920 possible $u$ values
in bases 2 through 14 and widths 2 and 3 agrees exactly with the binary-carry
enumerator. Every saved accepted outer shell also satisfies the derived
congruence $3u\equiv1\pmod{b-1}$. These checks corroborate the implementation;
Sections 2, 4, and 5 give the parameter-independent arguments.

## 7. Limits and follow-up questions

The generic core map extends the binary finite-core approach, but its
numerical form and width conditions differ. Its central value $z$ must be
nonnegative and fit its designated width; an image must also fit before
another map application is justified. A failed domain check is not evidence
that the original numerical trajectory reaches a palindrome.

The outer carry identity now makes longer bounded searches inexpensive
relative to enumerating all digit words. More substantially, the carry-word
language might admit a finite automaton or a direct arithmetic
classification. Compatible infinite core orbits for the admissible outer
shells in bases 14, 20, and 24 remain a separate research question here.
The obstruction for bases congruent to one modulo three explains why a
literal transplantation of this particular base-26 pattern cannot settle
the decimal problem.
