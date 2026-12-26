# Finite certificates for fixed contexts around returning cores

**English** · [简体中文](fixed-core-contexts.zh-CN.md) · [Topic index](topics.md)

A fixed pair of exterior words can preserve every exact returning core
in its base. The certificate consists of four transitions between five
pairs of fixed-width words. Its checks do not involve the inner width
or any sampled inner digits. In base 146 it proves the additional
constructor discovered in the complete carry grammar:

```math
K(C)=L\,145\,C\,0\,R,
\quad L=(36,82,112,49,55,72),\quad R=(72,55,50,111,81,37).
```

This is a sufficient certificate, not a classification of all core
constructors. It certifies internal returning chains. The standalone
integer represented by an internal word need not avoid palindromes;
an ordinary Lychrel conclusion requires a separate compatible shell.
No mathematical novelty or distinct numerical-orbit claim is made.

## 1. Exact source equations and fixed widths

Let $b\ge2$ be an integer, put $M=b-1$, and let $R_n$ reverse
exactly $n$ digits, retaining leading zeros. Define the partial raw
half-step and the ordinary core half-step by

```math
U_n(x)=x+bR_n(x)+M-b^n,\qquad V_n(x)=x+R_n(x)+1.
```

A valid returning chain $`(C_0,C_1,C_2,C_3)`$ has widths
$(n,n+1,n+1,n+2)$, where $n\ge1$, and satisfies

```math
C_1=U_n(C_0),\quad C_2=V_{n+1}(C_1),\quad
C_3=U_{n+1}(C_2),\quad V_{n+2}(C_3)=MC_0 0. \qquad\text{(1)}
```

An equality here includes the domain check that the integer fits the
stated nonnegative digit width. The last target has width $n+2$.
Words of leading digit zero remain at their stated width throughout.

## 2. Deriving the two context updates

Choose $k\ge1$ and two $k$-digit words $A,B$, of values $a,c$.
Their width-$`k`$ reversals have values $`a^*,c^*`$. Write $p=b^k$,
$q=b^n$, and let an arbitrary inner $n$-digit word $X$ have
value $x$ and reversal $`x^*`$. Then

```math
N=AXB=aqp+px+c,\qquad R_{n+2k}(N)=c^*qp+px^*+a^*. \qquad\text{(2)}
```

For the raw step, suppose its inner image is
$`z=x+bx^*+M-q`$, of width $n+1$. A proposed outer image
$A'ZB'$ has value $a'bqp+pz+c'$. Expanding (2), the defect is

```math
\begin{aligned}
U_{n+2k}(N)-(A'ZB')={}&
(a+bc^*+1-p-ba')pq\\
&+c+ba^*+M-Mp-c'.
\end{aligned}
\qquad\text{(3)}
```

Consequently the following finite update suffices:

```math
\boxed{a'=(a+bc^*+1-p)/b,\qquad
       c'=c+ba^*+M-Mp.} \qquad\text{(4)}
```

The quotient must be integral and both results must lie in $`[0,p)`$.
The two conditions have separate roles: integrality preserves the
boundary position; the ranges prevent a carry or borrow from changing
the prescribed width. In particular, integrality requires the final
digit of $A$ to be $M$ at each raw context step.

For the ordinary step, the inner image is
$`f=x+x^*+1`$ at the same width $n$. The corresponding expansion is

```math
V_{n+2k}(N)-(A'FB')=
(a+c^*-a')pq+c+a^*+1-p-c'. \qquad\text{(5)}
```

Thus the other update is

```math
\boxed{a'=a+c^*,\qquad c'=c+a^*+1-p,} \qquad\text{(6)}
```

again requiring both outputs in $`[0,p)`$. Equations (3) and (5)
are polynomial identities with independent symbols
$`b,p,q,a,a^*,c,c^*,x,x^*,a',c'`$. They hold before specializing
$p=b^k,q=b^n$, so no finite source-width bound enters the proof.

## 3. The four-transition certificate

Let $L,R$ be fixed words of equal width $k-1$, allowing both to be
empty. Start at

```math
(A_0,B_0)=(LM,0R).
```

Apply (4), (6), (4), (6), always at the same context width $k$.
Require all integrality and range checks, and require the final pair
to be

```math
(A_4,B_4)=(ML,R0). \qquad\text{(7)}
```

**Theorem.** If these finite checks succeed, then for every valid
same-base source chain (1), the words

```math
D_i=A_i C_i B_i\quad(0\le i<4)
```

form a valid returning chain. In particular $`D_0=K(C_0)=LMC_0 0R`$
has width $n+2k$.

**Proof.** Equations (3)--(6) identify the first three output values
with the displayed concatenations. Their widths are respectively
$n+2k+1,n+2k+1,n+2k+2$. Each is a word of legal digits of
that exact fixed width, so the intermediate domains hold even when
the leading digit is zero. For the last step (1) and (7) give

```math
A_4(MC_0 0)B_4=(ML)(MC_0 0)(R0)=M(LMC_0 0R)0=MD_0 0.
```

This is precisely the last return equation at width $n+2k$.
The construction therefore preserves all four equations and all their
domain conditions, independently of the source width. $\square$

## 4. Composition and the role of padding

Let $K_{L,R}$ and $K_{L',R'}$ be two certified contexts in the
same base. Their nesting is again a context:

```math
K_{L,R}(K_{L',R'}(X))
=(LML')\,MX0\,(R'0R). \qquad\text{(8)}
```

Its half-width is $k+k'$. More strongly, its five certified pairs are

```math
(\widetilde A_i,\widetilde B_i)=(A_i A'_i,B'_i B_i).
```

To check this directly, write $p=b^k,p'=b^{k'}$. If the first pair
has values $a,c$ and the second pair has values $u,v$, the composed values are
$ap'+u$ and $vp+c$, with reversals $`u^*p+a^*`$ and
$`c^*p'+v^*`$. Substitution into (4) gives the next left value
$`a_{\mathrm{next}}p'+u_{\mathrm{next}}`$ and next right value
$`v_{\mathrm{next}}p+c_{\mathrm{next}}`$; (6) gives the same relations.
Thus each intermediate word is the stated concatenation. At the final
pair it equals $M(LML')$ and $(R'0R)0$, proving closure.

Composition is associative because word concatenation is associative.
The certificates form a semigroup. One may adjoin the identity map
$X\mapsto X$ to obtain a monoid; that identity is outside the
$k\ge1$ representation used here.

For empty $L,R$ the certificate pairs alternate
$(M,0),(0,M),(M,0),(0,M),(M,0)$. This is ordinary padding
$X\mapsto MX0=\Phi^2(X)$ on returning cores, where $\Phi=V\circ U$.
Padding increases width by two; it is **not** the identity and need
not commute with other contexts.

## 5. Exact base-146 certificate

Here $k=7$. The complete context words, using decimal digit values,
are as follows.

| Phase | Left word $A_i$ | Right word $B_i$ |
| ---: | --- | --- |
| 0 | `36 82 112 49 55 72 145` | `0 72 55 50 111 81 37` |
| 1 | `36 118 48 16 104 127 73` | `72 127 105 17 47 118 36` |
| 2 | `73 90 95 34 64 108 145` | `0 109 63 33 96 90 73` |
| 3 | `73 18 40 128 98 27 109` | `109 27 97 129 41 18 72` |
| 4 | `145 36 82 112 49 55 72` | `72 55 50 111 81 37 0` |

The final pair is exactly $(145L,R0)$, so this context adds 14
digits to every returning base-146 core. For example the shortest core
and its full chain are

```
W = 36 10 92 9 37
Z = 36 45 102 102 46 36
F = 72 92 59 58 91 73
Y = 73 18 4 119 5 18 72
```

Applying this context after $r$ paddings gives the all-width family

```math
U_r=L\,145^{r+1}W0^{r+1}R,\qquad |U_r|=19+2r,
\quad r\ge0. \qquad\text{(9)}
```

The [complete base-146 language and constructor obstruction](core-constructor-obstructions.md)
give a separate graph-language proof of this constructor and show why
these words evade the previous constructors. That proof is independent
of the fixed-context arithmetic criterion above.

## 6. Relation to the earlier universal wrappers

For a valid outer chain $(W,Z,F,Y)$ with $`|W|=\ell`$, wrapper I
at extension $r\ge0$ has

```math
L=W0^{r+1}\overline F,\qquad R=\overline F M^{r+1}W,
\quad k=2\ell+r+3. \qquad\text{(10)}
```

Reading the four phase words in the
[universal wrapper theorem](universal-core-wrappers.md) gives the context
pairs

```math
\begin{array}{c|cc}
i&A_i&B_i\\\hline
0&W0^{r+1}\overline F M&0\overline F M^{r+1}W\\
1&ZM^r\overline Y&\overline Y0^rZ\\
2&F0^{r+1}\overline W M&0\overline W M^{r+1}F\\
3&YM^r\overline Z&\overline Z0^rY.
\end{array}
```

Substituting the outer chain equations into (4) and (6) verifies
these pairs and the required fifth pair. All have width $k$.
Thus wrapper I is a universal specialization of this certificate.

An attempted stronger claim, that wrapper II always fits the same
criterion when the inner source is advanced by $\Phi$, fails.
Its initial candidate pair is obtained from
$L=W0^{r+2}\overline W$, $R=\overline W M^{r+2}W$.
The middle boundary can move at a later phase, violating the fixed
split. For the valid binary chain

```
W = 0 1; Z = 0 1 0; F = 1 0 1; Y = 1 0 0 0
```

and $r=0$, the numerator in the second raw context update is odd,
so (4) cannot yield an integer. The earlier wrapper II theorem still
certifies its output: the failure is of this stronger fixed-context
ansatz. In the saved 71-source population, all 213 wrapper-I candidates
pass; 150 of 213 wrapper-II candidates pass and 63 fail, with every
failure retained in the artifact. These are finite audit counts,
not a classification of which outer sources admit wrapper II contexts.

## 7. Reproducible certificate and limits

The [library](../lychrelf/core_contexts.py) checks integrality, all fixed
widths, closure, and the validity of a supplied source before applying
a context. Its immutable context words include all five phase pairs.
The [certificate](../results/core_contexts.json) records 377 contexts:
13 padding contexts, 213 wrapper-I contexts, 150 successful wrapper-II
contexts, and the additional base-146 context. It also records all
7,203 applications and 35 composition applications, totaling 28,952
exact integer transitions. The 63 rejected attempts remain explicit.

The [independent validator](../scripts/validate_core_contexts.py) reads
the saved pairs without importing the constructor, checks the scalar
coefficient equations, reconstructs all requested application records,
and checks every digit through separate column arithmetic. The formal
generator compares both unrestricted polynomial identities exactly.

```bash
python3 scripts/certify_core_contexts.py
python3 scripts/validate_core_contexts.py
python3 -m unittest tests.test_core_contexts -v
```

This finite criterion does not assert that every preserving context has
this form, nor that iterating it finds a new accepting base. The proven
gain is a reusable source-independent construction and its exact
composition law. A separate graph proof is needed for completeness of
an entire core language; a compatible exterior shell is needed for
ordinary reverse-and-add palindrome avoidance.
