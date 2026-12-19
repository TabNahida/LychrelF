# Universal wrappers with two independent returning cores

The two previous insertion constructions are special cases of a more
general closure theorem. Two valid core chains in the same base may be
chosen independently, with unrelated widths, and the wrapping runs may
have any nonnegative extension. This produces a new valid returning
chain in every integer base $b\ge2$.

This is a constructive closure statement. It neither supplies an
accepting base without a source nor proves that the standalone canonical
integer represented by an internal core is Lychrel. Applying a compatible
outer shell remains a separate step. No novelty or orbit-separation claim
is made.

## 1. Independent sources and the operations

All words are most significant digit first and retain leading zeros.
Put $M=b-1$ and write a bar for digitwise complement to $M$. Let

$$\mathsf S=(W,Z,F,Y),\qquad\mathsf C=(V,D,E,H)$$

be two valid exact returning chains, of widths

$$
(\ell,\ell+1,\ell+1,\ell+2),\qquad
(m,m+1,m+1,m+2),\qquad\ell,m\ge1.
$$

Each chain separately satisfies the same four equations from
[the original insertion proof](universal-core-insertions.md). Neither
equality of the words nor equality of $\ell$ and $m$ is assumed.
For any integer $r\ge0$, define the following complete phase words.

| Phase | $\mathcal I_r(\mathsf S,\mathsf C)$ | $\mathcal {II}_r(\mathsf S,\mathsf C)$ |
| ---: | --- | --- |
| 0 | $W0^{r+1}\overline F M V0\overline F M^{r+1}W$ | $W0^{r+2}\overline W M E0\overline W M^{r+2}W$ |
| 1 | $ZM^r\overline Y D\overline Y0^rZ$ | $ZM^{r+1}\overline Z H\overline Z0^{r+1}Z$ |
| 2 | $F0^{r+1}\overline W M E0\overline W M^{r+1}F$ | $F0^{r+1}\overline F M V0\overline F M^{r+1}F$ |
| 3 | $YM^r\overline Z H\overline Z0^rY$ | $YM^r\overline Y D\overline Y0^rY$ |

Empty runs at $r=0$ are allowed. If $N$ denotes the phase-0 width,
the four widths in either column are $N,N+1,N+1,N+2$, where

$$
\boxed{N_{\mathcal I}=4\ell+m+6+2r,\qquad
       N_{\mathcal {II}}=4\ell+m+7+2r.}                       \tag{1}
$$

**Theorem.** Each column is a valid exact core chain: the fourth
arithmetic operation produces $M V_0 0$, where $V_0$ is that column's
phase-0 word. Every intermediate width condition is satisfied.

In the second operation the middle word at phase zero is the inner
image $E$, not an independently chosen word unrelated to the inner
chain. This distinction accounts for its extra digit in (1).

## 2. Source defects with independent width powers

Set $B=b^\ell$, $Q=b^m$, and $u=b^r$. Lowercase letters denote word
values; starred letters denote their fixed-width reversals. Define
outer source defects

$$
\begin{aligned}
\varepsilon_1&=z-w-bw^*-M+B,\\
\varepsilon_2&=f-z-z^*-1,\\
\varepsilon_3&=y-f-bf^*-M+bB,\\
\varepsilon_4&=y+y^*+1-MbB-bw,
\end{aligned}                                               \tag{2}
$$

and independent inner defects

$$
\begin{aligned}
\eta_1&=d-v-bv^*-M+Q,\\
\eta_2&=e-d-d^*-1,\\
\eta_3&=h-e-be^*-M+bQ,\\
\eta_4&=h+h^*+1-MbQ-bv.
\end{aligned}                                               \tag{3}
$$

Validity of the supplied chains means that all eight defects vanish.
For the formal calculation, keep all twenty variables
$b,B,Q,u,w,w^*,z,z^*,f,f^*,y,y^*,v,v^*,d,d^*,e,e^*,h,h^*$
independent. In particular, no experimental relation between the two
source widths or the run length enters the algebra.

For each output column let $x_i,x_i^*$ be the value and reversed value
at phase $i$. Define its actual four residuals by

$$
\begin{aligned}
\Delta_0&=x_0+bx_0^*+M-b^N-x_1,\\
\Delta_1&=x_1+x_1^*+1-x_2,\\
\Delta_2&=x_2+bx_2^*+M-b^{N+1}-x_3,\\
\Delta_3&=x_3+x_3^*+1-Mb^{N+1}-bx_0.
\end{aligned}                                               \tag{4}
$$

The phase-0 powers are respectively $b^6B^4Qu^2$ and
$b^7B^4Qu^2$. This retains the two source widths and run length
independently in every intermediate equation.

## 3. Concatenation calculation and all eight identities

For a word store its value, reversed value, and power as $(a,a^*,p)$.
The exact operations are

$$
\begin{aligned}
(a,a^*,p)(c,c^*,q)&=(aq+c,\ c^*p+a^*,\ pq),\\
\overline{(a,a^*,p)}&=(p-1-a,\ p-1-a^*,\ p).
\end{aligned}                                               \tag{5}
$$

The run triples are $0^r=(0,0,u)$ and
$M^r=(u-1,u-1,u)$, valid also at $r=0$. Runs of length $r+1$
or $r+2$ use powers $bu$ or $b^2u$. Thus (5) gives every output
value, reversal, and width directly from the phase table.

The collected coefficients are

$$
\begin{aligned}
\alpha&=b^6B^3Qu^2+1,\\
\beta&=b^4B^2Qu+bBu,\\
\gamma&=b^3B^2u,\\
\delta&=b^7B^3Qu^2-b^5B^2Qu-b^2Bu+1.
\end{aligned}                                               \tag{6}
$$

For example, splitting the phase-0 word of $\mathcal I_r$ into its
two $W$ words, two complements of $F$, central $V$, and maximum runs
gives

$$
x_0=\alpha w-\beta f+\gamma v+C_I,\qquad
C_I=\beta(bB-1)+M\gamma Q+B(bu-1).                           \tag{7}
$$

The first $W$ contributes $b^6B^3Qu^2w$ and the final $W$
contributes $w$. The two complement coefficients are
$b^4B^2Qu$ and $bBu$, while the middle word has coefficient
$b^3B^2u$. These terms explain every coefficient in (7).
Reversing the literal segments gives

$$
x_0^*=\alpha w^*-\beta f^*+\gamma v^*+C_I^*,\qquad
C_I^*=\beta(bB-1)+(bu-1)b^5B^3Qu+Mb^2B^2u.                  \tag{8}
$$

For the second wrapper, the two complemented $W$ words combine with
the two uncompensated $W$ words. Its first value is

$$
\begin{aligned}
x_0&=\delta w+\gamma e+C_{II},\\
C_{II}&=(b^5B^2Qu+b^2Bu)(B-1)
              +Mb^4B^2Qu+B(b^2u-1).
\end{aligned}                                               \tag{9}
$$

Applying (5) to the other rows and collecting terms in (4) gives all
four identities for the first wrapper:

$$
\boxed{\begin{aligned}
\Delta_0&=-\alpha\varepsilon_1+\beta\varepsilon_3-\gamma\eta_1,\\
\Delta_1&=-\alpha\varepsilon_2-\beta\varepsilon_4-\gamma\eta_2,\\
\Delta_2&=b\beta\varepsilon_1-\alpha\varepsilon_3-\gamma\eta_3,\\
\Delta_3&=b\beta\varepsilon_2+\alpha\varepsilon_4+\gamma\eta_4.
\end{aligned}}                                               \tag{10}
$$

The corresponding identities for the second wrapper are

$$
\boxed{\begin{aligned}
\Delta_0&=-\delta\varepsilon_1-\gamma\eta_3,\\
\Delta_1&=-\delta\varepsilon_2+\gamma\eta_4,\\
\Delta_2&=-\delta\varepsilon_3-b\gamma\eta_1,\\
\Delta_3&=\delta\varepsilon_4-b\gamma\eta_2.
\end{aligned}}                                               \tag{11}
$$

These are polynomial identities before imposing any source equation.
The generator compares every coefficient in the twenty-variable free
ring. Since (2)--(3) vanish, (10)--(11) prove (4) vanishes.

Every displayed intermediate word is a concatenation of valid digits
and fixed-width complements, so its value lies in its declared width
interval. The residual identities identify the actual arithmetic
results with those valid words in sequence. Therefore the proof checks
both partial-map domains as well as the final return. It does not
assume domain preservation from the final equality alone.

## 4. Relation to raw core stepping and the earlier insertions

If $\mathsf S=(W,Z,F,Y)$ is valid, its one-core-step shift is

$$\Phi\mathsf S=(F,Y,MW0,0ZM).                              \tag{12}$$

The first two equations for (12) are the last two source equations.
For $G=MW0$, its value and reversed value are
$g=MbB+bw$ and $g^*=bw^*+M$. Hence its next first intermediate is

$$g+bg^*+M-b^2B=bz+M=\operatorname{val}(0ZM).$$

The reversed value of $0ZM$, retained at width $\ell+3$, is
$Mb^2B+bz^*$. Therefore its second operation gives

$$bz+M+Mb^2B+bz^*+1=Mb^2B+bf=\operatorname{val}(MF0).$$

This proves (12), including its literal widths. It also explains
exactly how the earlier insertions fit into the new theorem:

$$
I(\mathsf S)=\mathcal I_0(\mathsf S,\Phi\mathsf S),\qquad
II(\mathsf S)=\mathcal {II}_0(\mathsf S,\mathsf S).             \tag{13}
$$

The first uses inner width $m=\ell+1$, and the second uses
$m=\ell$. Both therefore have width $5\ell+7$. The same choices
with extension $r$ have width $5\ell+7+2r$.

More generally, either source may itself be the result of any earlier
valid construction. For example, a width-$\ell$ outer chain and an
independently constructed width-$m$ inner chain may be mixed without
an equality-of-width constraint. No injectivity or commutativity of
arbitrary source histories is claimed by this closure theorem.

## 5. How the complete grammar suggested these operations

For the three [shared complete languages](shared-core-grammar.md),
the grammar contains a primitive branch $WaM\mathcal T aMW$,
with $a=0\overline F$. Its central core ranges over all of
$\mathcal T$, rather than just the original source image $F$.
This suggested making the inner core independent in the first
insertion. The second insertion suggested using the image of an
independent inner core, which leads to its alternating placement
of $E,H,V,D$ in the phase table.

The auxiliary grammar has the recursion $\mathcal R\supseteq
0\mathcal R M$. Following it repeatedly motivated the extra outside
zero/maximum runs. The needed run lengths differ between phases;
adding the same run everywhere would not express the correct widths.
The complete phase table was derived before claiming arbitrary runs.

The initial arithmetic probes checked 1,359 ordered pairs of saved
same-base source chains for each unextended construction. Additional
run-length probes also passed. These tests motivated the formal
calculation; the theorem follows from (10)--(11), not from their
finite range. The [exploration archive](../results/core_wrapper_exploration.json)
retains the actual scripts and output that led to those identities.

The closure theorem applies even in bases whose complete useful graph
does not have that grammar. Conversely, proving that these operators
generate every core in a particular base needs a separate language
argument. Such completeness is not inferred here from successful
generation of a finite list.

## 6. Implementation and independent verification

The implementation is in [core_wrappers.py](../lychrelf/core_wrappers.py).
Its public functions validate the digit and width shapes; callers must
supply chains already satisfying the arithmetic source equations.

```bash
python3 scripts/certify_core_wrappers.py
python3 scripts/validate_core_wrappers.py
python3 -m unittest tests.test_core_wrappers -v
```

The [certificate](../results/core_wrappers.json) binds the 71 existing
source chains in 13 bases. All 1,359 same-base ordered pairs are tested
with both wrappers and extensions $r=0,1,3$: 8,154 constructed chains
and 32,616 arithmetic transitions. It also checks the 71 raw shifts
and all 142 specializations in (13). Constructed word hashes bind each
record without duplicating the source words throughout the archive.

The [independent validator](../scripts/validate_core_wrappers.py) imports
neither the constructors nor the generator's polynomial code. It
substitutes both source chains into twelve independent variables first,
then parses a separate literal token table. It builds reversed words
by reversing the token order and uses a radix-16 univariate encoding
with conservative degree checks at every operation. All eight residuals
vanish identically, by a different route from the defect decompositions.

For each saved pair it independently reconstructs the words, verifies
their hash and widths, and checks every operation by literal column
addition and subtraction. This audits 1,741,596 constructed digits and
checks equality with the entire requested pair/kind/extension population,
including absence of duplicated or missing records. The result is in
[the validation record](../results/core_wrapper_validation.json).

Five tests include unrelated source widths, nested sources, binary
leading-zero cores, exact recovery of the old insertions, both formal
proofs, and rejection of a changed intermediate word. The source base
range is unchanged; arbitrary source widths and run lengths follow
from the polynomial identities and digit-domain argument.
