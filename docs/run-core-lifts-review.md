# Independent algebra review of run-extended core lifts

This note independently expands the
[run-extended word constructions](run-core-lifts.md) implemented in
`lychrelf/run_core_lifts.py`. It checks the unrestricted algebra,
including zero-length runs at the smallest parameters, and explains
why different run parameters may occur in a palindromic symbol word.
It does not assert a new accepting base or a novelty claim.

## 1. Assumptions and notation

Let the base be any integer $b\ge2$, put $B=b^\ell$, and let
$W,Z,F,Y$ be valid fixed-width digit words of lengths
$\ell,\ell+1,\ell+1,\ell+2$, respectively. Their values and
fixed-width reversed values are denoted by $w,z,f,y$ and
$w^*,z^*,f^*,y^*$. Assume

$$
\begin{aligned}
z+1&=w+bw^*+b-B,\\
f&=z+z^*+1,\\
y+1&=f+bf^*+b-bB,\\
g:=y+y^*+1&=(b-1)bB+bw.
\end{aligned}                                                    \tag{1}
$$

Set $M=b-1$ and let a bar mean digitwise complement with the full
stated width retained. Choose $m\ge0$ and write $u=b^m$.

The phase blocks are

$$
\begin{aligned}
A_m:&\quad
W0^{m+1}\overline F M^{m+1},\quad
ZM^m\overline Y0^m,\quad
F0^{m+1}\overline W M^{m+1},\quad
YM^m\overline Z0^m;\\
B_m:&\quad
W0^{m+2}\overline W M^{m+2},\quad
ZM^{m+1}\overline Z0^{m+1},\quad
F0^{m+1}\overline F M^{m+1},\quad
YM^m\overline Y0^m.
\end{aligned}                                                    \tag{2}
$$

The four widths are equal within either row: $2\ell+3+2m$ for
$A_m$ and $2\ell+4+2m$ for $B_m$. Thus the alternative parameters
$r=m+1$ and $s=m+2$ require exactly $r\ge1$ and $s\ge2$.
The empty runs when $m=0$ are legitimate words of width zero and
value zero; their power of the base is one. No positive-width
assumption is silently imposed on these runs.

## 2. Direct block expansions

Let $h,j,q,s$ be the four block values, and let a star again indicate
their fixed-width reversals. In each table, $R$ is the power of the
base corresponding to the common block width.

For $A_m$, $R=b^3B^2u^2$:

| Block | Value | Fixed-width reversal |
| --- | --- | --- |
| $H_W$ | $b^3Bu^2w+b^2Bu-buf-1$ | $R-bBu(1+f^*)+w^*$ |
| $H_Z$ | $b^2Bu^2(z+1)-u(y+1)$ | $b^3B^2u-bBu\,y^*-bB+z^*$ |
| $H_F$ | $b^2Bu^2f+bBu-buw-1$ | $R-b^2Bu(1+w^*)+f^*$ |
| $H_Y$ | $bBu^2(y+1)-u(z+1)$ | $b^3B^2u-b^2Bu\,z^*-b^2B+y^*$ |

For example, with $r=m+1$, the first value is

$$
w b^{\ell+1+2r}+(b^{\ell+1}-1-f)b^r+(b^r-1)
=b^3Bu^2w+b^2Bu-buf-1.
$$

Reversing the second word puts $m$ zero digits first. Those zeros
remain part of its width, but contribute no value. The remaining
value is

$$
(b^2B-1-y^*)ubB+(u-1)bB+z^*
=b^3B^2u-bBu\,y^*-bB+z^*.
$$

For $B_m$, $R=b^4B^2u^2$:

| Block | Value | Fixed-width reversal |
| --- | --- | --- |
| $H_W$ | $(b^4Bu^2-b^2u)w+b^2Bu-1$ | $R-b^2Bu(1+w^*)+w^*$ |
| $H_Z$ | $(b^3Bu^2-bu)(z+1)$ | $b^3B^2u-b^2Bu\,z^*-bB+z^*$ |
| $H_F$ | $(b^3Bu^2-bu)f+b^2Bu-1$ | $R-b^2Bu(1+f^*)+f^*$ |
| $H_Y$ | $(b^2Bu^2-u)(y+1)$ | $b^4B^2u-b^2Bu\,y^*-b^2B+y^*$ |

These expansions use only concatenation, the all-maximum-digit value
$b^a-1$, and the fixed-width complement value $b^a-1-x$.

## 3. Four unrestricted coefficient checks

For $n$ repetitions let $S_n=1+R+\cdots+R^{n-1}$, with $S_0=0$.
A block $H$ of value $h$ before a tail $C$ of width $a$ and value $c$
has value $c+b^ahS_n$ and reversed value

$$c^*+\bigl(c^*(R-1)+h^*\bigr)S_n.$$

The constant terms in the four desired core equations are (1). Their
left-hand coefficients of $S_n$ are therefore

$$
\begin{aligned}
C_1&=Bh+b\{w^*(R-1)+h^*\}-B(R-1),\\
C_2&=bBj+z^*(R-1)+j^*,\\
C_3&=bBq+b\{f^*(R-1)+q^*\}-bB(R-1),\\
C_4&=b^2Bs+y^*(R-1)+s^*.
\end{aligned}                                                    \tag{3}
$$

The required right-hand coefficients are, respectively,

$$bBj,\quad bBq,\quad b^2Bs,\quad (b-1)bB(R-1)+bBh.       \tag{4}$$

For $A_m$, substituting the first table into (3) and using (1) gives

$$
\begin{aligned}
C_1&=R(z+1)-bBu(y+1),\\
C_2&=Rf+b^2Bu(B-w)-bB,\\
C_3&=R(y+1)-b^2Bu(z+1),\\
C_4&=Rg+b^2Bu(bB-f)-b^2B.
\end{aligned}                                                    \tag{5}
$$

Each line is exactly the corresponding expression in (4). For
example, the non-$R$ part of the first coefficient reduces as

$$
u\{b^2B^2-bBf-b^2B(1+f^*)\}
=bBu\{bB-f-b-bf^*\}=-bBu(y+1).
$$

For $B_m$, put $T=R-b^2Bu$. The same substitution gives

$$
\begin{aligned}
C_1&=T(z+1),\\
C_2&=Tf+b^3B^2u-bB,\\
C_3&=T(y+1),\\
C_4&=Tg+b^4B^2u-b^2B.
\end{aligned}                                                    \tag{6}
$$

These again equal (4). In the last line the correction is
$b^4B^2u-b^2B$, which equals $T$ only when $u=1$. Thus the
shortest-run formula $T(g+1)$ must not be used unchanged for $m>0$.
Expanding the right side of (4) directly gives

$$Rg-b^3Bu\,w+b^3B^2u-b^2B
=Tg+b^4B^2u-b^2B,$$

where the equality uses $g=(b-1)bB+bw$.

Equations (3)--(6) prove all four identities for every $n\ge0$,
every $m\ge0$, and every base $b\ge2$ satisfying the source-chain
assumptions. Displayed digit words supply all necessary width bounds.

## 4. Unequal parameters in a palindromic symbol sequence

A symbol is the full pair $(A,m)$ or $(B,m)$, not merely its letter.
Take any finite palindrome $e_1\cdots e_k$ in these symbols. Different
symbols can have different widths $L_e$. For each distinct symbol set

$$S_e=\sum_{j:e_j=e}b^{\sum_{i>j}L_{e_i}},\qquad
N=\sum_jL_{e_j}.$$

Then telescoping gives

$$b^N-1=\sum_e(b^{L_e}-1)S_e.$$

For a phase with tail $C$ of width $a$, concatenate its phase block
for each symbol in the stated order and then append $C$. Its value is
$c+b^a\sum_e h_eS_e$. Reversal reverses the order of symbols as
well as each block. The palindrome condition restores the same
sequence of symbols and widths. Its reversed value is consequently

$$c^*+\sum_e\{c^*(b^{L_e}-1)+h_e^*\}S_e.$$

The constant core equations are (1); the coefficient for every
distinct symbol is one of the separately proved instances of
(3)--(6). This proves the mixed construction, including an empty
symbol sequence. It requires no independence of the numbers $S_e$.
Palindromicity of the letters alone, with nonmatching mirrored run
parameters, is not justified by this argument.

## 5. Certificate and implementation assessment

`scripts/certify_run_core_lifts.py` independently checks the same
all-base construction using formal segment concatenation in a free
integer polynomial ring, with an additional variable $u=b^m$.
Its eight one-block core equations have degree at most two in $u$.
Checking all their coefficients proves the one-block identities.
Because the original constant equations hold and the general
repetition formula is linear in $S_n$, those identities also imply
the four block coefficients above; a separate unbounded search in
$n$ is unnecessary.

The implementation uses the exact words in (2), preserves leading
zeros, and checks the full pair sequence for palindromicity. Its
docstrings correctly state that it checks source shape rather than
certifying the source core equations. No correctness defect was
found in the reviewed construction or in the formal-certificate
argument. A compatible outer shell is still a separate hypothesis
for turning the resulting returning cores into Lychrel families.

The review's block and coefficient tables were also compared against
actual words for all 71 archived source chains at $m=0,1,2,7$:
568 block-system cases, 4544 value/reversal formulas, and 2272 coefficient
reductions agreed. The main proof's one-copy tables, six shell-width
rows, and archived counts were checked against these expansions and
the source artifacts. These finite comparisons audit transcription;
the unrestricted proof is Sections 1--4 above.
