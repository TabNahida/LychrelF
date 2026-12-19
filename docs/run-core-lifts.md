# Universal core lifts with arbitrary internal run lengths

The [two universal core lifts](universal-core-lifts.md) extend to arbitrary
internal runs of zeros and maximum digits. This supplies a further
independently selectable parameter in every accepting core base, and a
countable alphabet of blocks that may be mixed palindromically. The result
preserves an existing returning core; it does not find new accepting bases.
No literature novelty or injectivity of all parameter tuples is claimed.

## 1. Assumptions and the extended blocks

Fix an integer base $b\ge2$, write $M=b-1$, and use most-significant-first
words. Reversal and digitwise complement $\overline X$ retain the full
stated width, including leading zeros. A returning chain $W,Z,F,Y$ has
widths $\ell,\ell+1,\ell+1,\ell+2$, where $\ell\ge1$. Write its values
as $w,z,f,y$, its fixed-width reversals as $w^*,z^*,f^*,y^*$, and put
$B=b^\ell$. The assumptions are exactly

$$
\begin{aligned}
z&=w+bw^*+b-1-B,& f&=z+z^*+1,\\
y&=f+bf^*+b-1-bB,& g:=y+y^*+1&=(b-1)bB+bw.
\end{aligned}                                                     \tag{1}
$$

In particular the final word is $G=MW0$. All four given words must fit
their stated widths. These are the original core equations, not ordinary
reverse-and-add on $W$ alone; an outer shell is needed for the latter.

There are two block systems:

| System | $W$ phase | $Z$ phase | $F$ phase | $Y$ phase | Common width |
| --- | --- | --- | --- | --- | --- |
| A, $r\ge1$ | $W0^r\overline F M^r$ | $ZM^{r-1}\overline Y0^{r-1}$ | $F0^r\overline W M^r$ | $YM^{r-1}\overline Z0^{r-1}$ | $2\ell+1+2r$ |
| B, $s\ge2$ | $W0^s\overline W M^s$ | $ZM^{s-1}\overline Z0^{s-1}$ | $F0^{s-1}\overline F M^{s-1}$ | $YM^{s-2}\overline Y0^{s-2}$ | $2\ell+2s$ |

Call the four blocks $H_W,H_Z,H_F,H_Y$ for either chosen row. For every
$n\ge0$ the chain

$$
(H_W^nW,\ H_Z^nZ,\ H_F^nF,\ H_Y^nY)                         \tag{2}
$$

again satisfies (1), with core width $\ell+nL$. This is the first theorem.
The earlier A and B lifts are the cases $r=1$ and $s=2$.

For the implementation use $m\ge0$: A has $r=m+1$ and width
$L_A(m)=2\ell+3+2m$, while B has $s=m+2$ and width
$L_B(m)=2\ell+4+2m$. These are separate selectable parameters from
the repetition count $n$ and the outer-shell growth parameter $k$.

## 2. Complete one-copy calculation for A

Put $q=b^r$. Let $V_i$ and $R_i$ be the value and fixed-width reversal
of the four one-copy words $H_WW,H_ZZ,H_FF,H_YY$. Concatenation and
$\operatorname{val}(\overline X)=b^{|X|}-1-\operatorname{val}(X)$ give

| Phase | $V_i$ | $R_i$ |
| ---: | --- | --- |
| 0 | $bB^2wq^2+B(bB-f)q+w-B$ | $bB^2(w^*+1)q^2-B(f^*+1)q+w^*$ |
| 1 | $bB^2(z+1)q^2-B(y+1)q+z$ | $bB^2z^*q^2+B(b^2B-y^*)q+z^*-bB$ |
| 2 | $bB^2fq^2+bB(B-w)q+f-bB$ | $bB^2(f^*+1)q^2-bB(w^*+1)q+f^*$ |
| 3 | $bB^2(y+1)q^2-bB(z+1)q+y$ | $bB^2y^*q^2+bB(bB-z^*)q+y^*-b^2B$ |

For example, the first word is $W0^r\overline F M^rW$. Its value is

$$
w(bB)Bq^2+(bB-1-f)Bq+(q-1)B+w,
$$

which is the first entry above. Reversing its five segments gives the
first $R_i$. All other entries follow by the same fixed-width rule.
Its input width is $N=3\ell+1+2r$, hence $b^N=bB^3q^2$.

The first core operation has value $V_0+bR_0+b-1-b^N$. Its three
coefficients, from degree two to zero in $q$, are

$$
\begin{aligned}
bB^2\{w+b(w^*+1)-B\}&=bB^2(z+1),\\
B\{bB-f-b(f^*+1)\}&=-B(y+1),\\
w-B+bw^*+b-1&=z.
\end{aligned}
$$

Thus it is exactly $V_1$. For the next operation $V_1+R_1+1$,
the coefficients are $bB^2f$, $B(b^2B-g)=bB(B-w)$, and $f-bB$,
so its value is $V_2$. The third operation substitutes the other
shifted identity in (1) and gives $V_3$. For the last operation,

$$
V_3+R_3+1
=bB^2gq^2+bB(bB-f)q+g-b^2B
=(b-1)b^{N+1}+bV_0.                                      \tag{3}
$$

Here $g=(b-1)bB+bw$ proves both the leading and constant coefficient
equalities. The final expression is precisely the word $M(H_WW)0$.
This proves the entire one-copy chain. The explicit words have widths
$N,N+1,N+1,N+2$ and valid digits, so the intermediate width conditions
are also proved, even when an original core begins with zero.

## 3. Complete one-copy calculation for B

Now put $q=b^s$. For the four B words the corresponding table is

| Phase | $V_i$ | $R_i$ |
| ---: | --- | --- |
| 0 | $B^2wq^2+B(B-w)q+w-B$ | $B^2(w^*+1)q^2-B(w^*+1)q+w^*$ |
| 1 | $B^2(z+1)q^2-B(z+1)q+z$ | $B^2z^*q^2+B(bB-z^*)q+z^*-bB$ |
| 2 | $B^2fq^2+B(bB-f)q+f-bB$ | $B^2(f^*+1)q^2-B(f^*+1)q+f^*$ |
| 3 | $B^2(y+1)q^2-B(y+1)q+y$ | $B^2y^*q^2+B(b^2B-y^*)q+y^*-b^2B$ |

The input width is $N=3\ell+2s$, so $b^N=B^3q^2$. Substitution gives
the first three identities exactly as before. For clarity, the first
identity has leading coefficient
$B^2\{w+b(w^*+1)-B\}=B^2(z+1)$ and linear coefficient
$B\{B-w-b(w^*+1)\}=-B(z+1)$. The second has linear coefficient
$B\{bB-z^*-z-1\}=B(bB-f)$. The third again uses the definition
of $y$. Finally

$$
V_3+R_3+1
=B^2gq^2+B(b^2B-g)q+g-b^2B
=(b-1)b^{N+1}+bV_0.                                      \tag{4}
$$

A direct word description explains the parameter bound. Suppose a valid
pair of core operations $C\to D\to E$ has respective fixed widths
$a,a+1,a+1$. For any run length $t\ge1$, the first core operation takes
$C0^t\overline C M^tC$ to
$DM^{t-1}\overline D0^{t-1}D$; the next operation takes it to
$E0^{t-1}\overline E M^{t-1}E$.
These claims follow from the first two rows of the same formulas, with
the original width substituted. Applying this twice with $C=W,t=s$
and then $C=F,t=s-1$ ends at

$$
G0^{s-2}\overline G M^{s-2}G
=MW0^{s}\overline W M^{s}W0
=M(H_WW)0.                                                \tag{5}
$$

All exponents are nonnegative precisely on the stated sufficient domain
$s\ge2$. No assertion about extending this formula to negative run
lengths is made.

## 4. From one copy to arbitrary repetitions

This step is necessary: one correct lifted word alone does not prove
closure under repetition. For a fixed block system let $R=b^L$ and
$S_n=1+R+\cdots+R^{n-1}$, with $S_0=0$. A block of value $h$ before a
tail of value $c$ and width $a$ gives

$$
\begin{aligned}
\operatorname{val}(H^nC)&=c+b^a hS_n,\\
\operatorname{val}((H^nC)^{\rm rev})
 &=c^*+\{c^*(R-1)+h^*\}S_n,\\
b^{a+nL}&=b^a+b^a(R-1)S_n.
\end{aligned}                                               \tag{6}
$$

Every equation to be proved is affine in $S_n$. At $n=0$ its constant
residual vanishes by (1); at $n=1$, $S_n=1$ and its whole residual
vanishes by Sections 2 or 3. Therefore the remaining coefficient
vanishes. Equation (2) follows for every $n\ge0$, without interpolation
from a finite collection of longer repeated examples.

## 5. A countable alphabet of palindromic mixtures

Take any finite palindrome in the symbols

$$
\mathcal A=\{A_m:m\ge0\}\cup\{B_m:m\ge0\}.
$$

Each symbol specifies both its kind and its run extension. Concatenate
the corresponding phase blocks, then append the original phase tail.
The resulting four words form a returning chain. The empty palindrome
recovers the original chain. For example $A_1A_7B_2A_7A_1$ is allowed;
palindromicity of kind letters alone would not establish this theorem.

Here is the unequal-width calculation. Let the chosen sequence be
$e_1\cdots e_t$, let $D=\sum_iL_{e_i}$, and for every symbol appearing
in it define

$$
S_e=\sum_{j:e_j=e}b^{\sum_{i>j}L_{e_i}}.
$$

Telescoping gives $b^D=1+\sum_e(b^{L_e}-1)S_e$. Its phase word has
value $c+b^a\sum_eh_eS_e$. Reversal reverses the symbol order, which
is unchanged because the complete symbol sequence is a palindrome.
Its fixed-width reversal therefore has value

$$
c^*+\sum_e\{c^*(b^{L_e}-1)+h_e^*\}S_e.                    \tag{7}
$$

Every core-equation residual is a constant plus one coefficient per
symbol. The constant is (1), and each separate coefficient was proved
zero in Section 4. Hence the sum vanishes. The numbers $S_e$ need not
be algebraically independent. This proves a sufficient construction;
it does not make symbol palindromicity necessary or make its digit
encoding universally injective.

## 6. Consequences for full Lychrel families

Supply any compatible outer words $U,V,P,Q$ from a proved shell family.
For a lifted chain $W',Z',F',Y'$, the four ordinary phases are

$$
\begin{aligned}
UM^kW'0^kV&\longrightarrow P0^{k-1}Z'M^{k-1}Q\\
&\longrightarrow UM^kF'0^kV\\
&\longrightarrow P0^{k-1}Y'M^{k-1}Q\\
&\longrightarrow UM^{k+1}W'0^{k+1}V.
\end{aligned}                                               \tag{8}
$$

The original outer equations and the newly proved core equations give
these transitions for every $k\ge1$. The endpoint inequalities of the
original shell remain in force. Thus every phase is nonpalindromic.
For each fixed choice of the lifted core, induction in $k$ proves one
infinite trajectory; no growing lower bound on the initial $k$ is used.

For the [six recently certified shell bases](discovered-shell-families.md),
the seed width at shell parameter $k$ is

$$
D_0+2(k-1)+nL_A(m)\quad\hbox{or}\quad D_0+2(k-1)+nL_B(m).
$$

| Base | Original core width | $D_0$ at $k=1$ | $L_A(m)$ | $L_B(m)$ |
| ---: | ---: | ---: | --- | --- |
| 950 | 150 | 1265 | $303+2m$ | $304+2m$ |
| 1010 | 15 | 1478 | $33+2m$ | $34+2m$ |
| 1106 | 12 | 1095 | $27+2m$ | $28+2m$ |
| 1502 | 95 | 1852 | $193+2m$ | $194+2m$ |
| 1538 | 30 | 2039 | $63+2m$ | $64+2m$ |
| 1634 | 186 | 433 | $375+2m$ | $376+2m$ |

The parameters $m,n,k$ are independently selectable in their domains.
Different tuples may encode the same core or related numerical tails;
the table makes no distinct-orbit or global minimum-seed claim.

## 7. Reproducible formal and arithmetic checks

```sh
python3 scripts/certify_run_core_lifts.py
python3 scripts/validate_run_core_lifts.py
python3 -m unittest discover -s tests -p 'test_run_core_lifts.py' -v
```

The generator builds values and reversals from symbolic segments. It
uses polynomials of degree at most two in $u=b^m$, with coefficients in
the free integer ring on $b,B,w,w^*,z^*,f^*$. It substitutes (1) to
eliminate $z,f,y,y^*$, then checks all 24 coefficients of the eight
equation residuals. This is an exact identity check, not a finite
parameter sample. The width and digit arguments remain in Sections 1--3.

The independent validator constructs the two explicit tables in this
document, without importing the new constructor or the generator's
algebra. It embeds the seven-variable ring in sparse univariate
polynomials with exponent radix 16. Every intermediate multidegree is
tracked and stays below 16, so distinct monomials cannot collide. All
eight table identities vanish exactly. Integer checks then bind the
tables to actual words, including zero-length runs in the boundary cases.

The archived audit covers 71 source chains in 13 bases, 2272 actual-word
coefficient identities, 1704 repeated lifted chains, and 213 unequal-run
mixed palindromes. These include every short symbolic witness used by
the earlier lift audit and the six longer new cores. There are also 576
full-shell transitions checked with both integer arithmetic and digit
arrays. The independent explicit-table audit checks 2272 table rows and
replays every saved lifted or mixed chain and every full-shell transition.
The $m=0$ blocks agree literally with the earlier two lifts.

See [the construction archive](../results/run_core_lifts.json),
[independent validation](../results/run_core_lift_validation.json),
and [the reusable constructors](../lychrelf/run_core_lifts.py).
Both artifacts bind their source files by SHA256. The algebra proves
the parameter-uniform theorem; the finite audits check its implementation
and its connection to the saved source cores.

The [independent algebra review](run-core-lifts-review.md) gives a
second derivation through the individual block values, their reversals,
and all four repetition coefficients for each system.
