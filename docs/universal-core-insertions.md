# Two universal insertions suggested by the complete core grammar

The two words first obtained as missing members of a fixed-source
run-lift family are valid for **every** returning core chain, in every
integer base $b\ge2$. Their validity does not depend on the complete
seven-junction grammar occurring in that base.

This note proves the two constructions by displaying all intermediate
words and expressing each new arithmetic defect as a linear combination
of the original four defects. Both constructions take a core of width
$\ell$ to one of width $5\ell+7$. They preserve an existing accepting
base; they do not discover one. No novelty, converse, universal unique
encoding, or ordinary-orbit separation is asserted.

## 1. Source assumptions and the two outputs

Use most-significant-first fixed-width words. Put $M=b-1$, let a bar
denote digitwise complement to $M$, and retain all leading zeros under
reversal and concatenation. Suppose $W,Z,F,Y$ are valid digit words
of widths $\ell,\ell+1,\ell+1,\ell+2$, with $\ell\ge1$, satisfying
the exact returning-core chain. Write their values as $w,z,f,y$ and
their fixed-width reversals as $w^*,z^*,f^*,y^*$. With $B=b^\ell$,
the assumptions are

$$
\begin{aligned}
z&=w+bw^*+M-B,\\
f&=z+z^*+1,\\
y&=f+bf^*+M-bB,\\
y+y^*+1&=MbB+bw.
\end{aligned}                                                \tag{1}
$$

After these four arithmetic operations the returned core is $G=MW0$.
Also put $H=0ZM$, of width $\ell+3$.
This is the first intermediate word obtained from $G$ by the exact
padding identity; it is also a valid literal word directly from its
definition. Define

$$
\begin{aligned}
I(W)&=W0\overline F M\,F0\overline F M\,W,\\
II(W)&=W00\overline W M\,F0\overline W MM\,W.
\end{aligned}                                                \tag{2}
$$

The notation includes the uniquely determined source chain, not just a
freely selected word $F$. Each output has width $N=5\ell+7$.

For the base-26 source $W=\texttt{6E7}$ and $F=\texttt{DGFD}$,
using the alphabet `0123456789ABCDEFGHIJKLMNOP`, the two width-22
outputs are

```text
I(W)  = 6E70C9ACPDGFD0C9ACP6E7
II(W) = 6E700JBIPDGFD0JBIPP6E7
```

Either can replace $W$ in the [existing base-26 shell](base26-core-analysis.md)
$\texttt{1N5ELA6C}\,P^k W0^k\,\texttt{D59ME5N}$ for every $k\ge1$.
The source shell proof supplies the unchanged nonpalindromic endpoints.

**Theorem.** Both words in (2) satisfy the exact two-core-map return,
with every intermediate width condition. The following are their full
four-phase chains:

| Phase | Insertion I | Insertion II |
| ---: | --- | --- |
| 0 | $W0\overline F M F0\overline F M W$ | $W00\overline W M F0\overline W MM W$ |
| 1 | $Z\overline Y Y\overline Y Z$ | $ZM\overline Z Y\overline Z0Z$ |
| 2 | $F0\overline W M G0\overline W M F$ | $F0\overline F G\overline F MF$ |
| 3 | $Y\overline Z H\overline ZY$ | $Y\overline Y Z\overline YY$ |

For both columns the widths are $N,N+1,N+1,N+2$. The operation after
phase 3 produces exactly $M V_0 0$, where $V_0$ is the phase-0 word.
Here and below a word may have a zero first digit without losing its
specified width.

## 2. Exact concatenation and the source defects

For a word $C$, store the triple

$$(v_C,r_C,p_C)=(\operatorname{val}(C),
                 \operatorname{val}(C^{\rm rev}),b^{|C|}).$$

Concatenation and complement obey

$$
\begin{aligned}
(v_{AB},r_{AB},p_{AB})
  &=(v_Ap_B+v_B,\ r_Bp_A+r_A,\ p_Ap_B),\\
(v_{\overline A},r_{\overline A},p_{\overline A})
  &=(p_A-1-v_A,\ p_A-1-r_A,\ p_A).
\end{aligned}                                                \tag{3}
$$

These identities apply to zero digits, maximum digits, and words with
leading zeros. They supply every entry of the phase table without
guessing the carries of a long output word.

For the algebra, temporarily treat
$b,B,w,w^*,z,z^*,f,f^*,y,y^*$ as independent variables. Define four
source defects, with signs fixed as follows:

$$
\begin{aligned}
E_1&=z-w-bw^*-M+B,\\
E_2&=f-z-z^*-1,\\
E_3&=y-f-bf^*-M+bB,\\
E_4&=y+y^*+1-MbB-bw.
\end{aligned}                                                \tag{4}
$$

They vanish on precisely the four source equations (1). Let $v_i,r_i$
be the values and reversals of the new phase words, and set

$$
\begin{aligned}
\Delta_0&=v_0+br_0+M-b^N-v_1,\\
\Delta_1&=v_1+r_1+1-v_2,\\
\Delta_2&=v_2+br_2+M-b^{N+1}-v_3,\\
\Delta_3&=v_3+r_3+1-Mb^{N+1}-bv_0.
\end{aligned}                                                \tag{5}
$$

The powers in (5) are $b^N=b^7B^5$ and $b^{N+1}=b^8B^5$.
These are the four actual new core-equation residuals, with the
original specified widths. No reversal of a value outside its width
is used.

## 3. Insertion I: complete value table and reduction

Define

$$
\begin{aligned}
\kappa&=b^7B^4,&\rho&=\kappa+1,\\
\eta&=b^5B^3-b^3B^2+bB,&
C&=b^6B^4-b^4B^3+b^2B^2-B.
\end{aligned}
$$

Notice $bC=\kappa-\eta$. Applying (3) to the insertion-I words gives

| Phase | $v_i$ | $r_i$ |
| ---: | --- | --- |
| 0 | $\rho w-\eta f+C$ | $\rho w^*-\eta f^*+bC$ |
| 1 | $\rho z-\eta y+bC$ | $\rho z^*-\eta y^*+bC$ |
| 2 | $\rho f-b\eta w+C-MB$ | $\rho f^*-b\eta w^*+\kappa-b\eta$ |
| 3 | $\rho y-b\eta z+\kappa-b\eta$ | $\rho y^*-b\eta z^*+bC-bMB$ |

For example, the first value expands directly as

$$
\begin{aligned}
v_0={}&b^7B^4w+b^5B^3(bB-1-f)+Mb^4B^3\\
     &+b^3B^2f+bB(bB-1-f)+MB+w\\
   ={}&\rho w-\eta f+C.
\end{aligned}
$$

The reversed value is obtained by reversing the nine segments, using
their full widths, and collecting the $w^*,f^*$ terms. The other rows
follow by the same two rules in (3), including the literal definitions
$G=MW0$ and $H=0ZM$.

Substitution into (5) gives the exact polynomial identities

$$
\boxed{\begin{aligned}
\Delta_0&=-\rho E_1+\eta E_3,\\
\Delta_1&=-\rho E_2-\eta E_4,\\
\Delta_2&=b\eta E_1-\rho E_3,\\
\Delta_3&=b\eta E_2+\rho E_4.
\end{aligned}}                                               \tag{6}
$$

For an explicit first-row check,

$$
\begin{aligned}
\Delta_0={}&\rho(w+bw^*-z)-\eta(f+bf^*-y)\\
 &+C(1+b^2-b)+M-b^7B^5.
\end{aligned}
$$

Using $w+bw^*-z=B-M-E_1$ and
$f+bf^*-y=bB-M-E_3$, the variable terms become the first line of
(6). The remaining constant vanishes by direct substitution:

$$\rho(B-M)-\eta(bB-M)+C(1+b^2-b)+M-b^7B^5=0.$$

The remaining three rows are obtained by the same collection of
coefficients; (6) records all of them before imposing $E_i=0$.
Consequently all four new residuals vanish whenever (1) holds.

## 4. Insertion II: complete value table and reduction

Retain $\kappa=b^7B^4$ and put

$$\delta=\kappa-b^5B^3-b^2B+1,\qquad \iota=b^3B^2.$$

For compactness define five constants, all polynomials in $b,B$:

$$
\begin{aligned}
u_0&=b^5B^4-b^4B^3+b^2B^2-B,\\
u_1&=\kappa-b^5B^3+\iota-b^2B,\\
u_{1r}&=b^6B^4-b^5B^3+\iota-bB,\\
u_2&=b^6B^4-b^4B^3+\iota-bB,\\
u_3&=\kappa-b^5B^3+b\iota-b^2B.
\end{aligned}
$$

Direct concatenation gives

| Phase | $v_i$ | $r_i$ |
| ---: | --- | --- |
| 0 | $\delta w+\iota f+u_0$ | $\delta w^*+\iota f^*+u_1$ |
| 1 | $\delta z+\iota y+u_1$ | $\delta z^*+\iota y^*+u_{1r}$ |
| 2 | $\delta f+b\iota w+u_2$ | $\delta f^*+b\iota w^*+u_3$ |
| 3 | $\delta y+b\iota z+u_3$ | $\delta y^*+b\iota z^*+u_3$ |

In particular, the two phase-1 constants differ: the zero in
$ZM\overline ZY\overline Z0Z$ changes position under reversal.
The value and reversed-value columns must not be identified.

With the same defects and residuals as (4)--(5), these expressions give

$$
\boxed{\begin{aligned}
\Delta_0&=-\delta E_1-\iota E_3,\\
\Delta_1&=-\delta E_2+\iota E_4,\\
\Delta_2&=-b\iota E_1-\delta E_3,\\
\Delta_3&=-b\iota E_2+\delta E_4.
\end{aligned}}                                               \tag{7}
$$

Equations (6) and (7) are identities in the free integer polynomial
ring on all ten variables. They establish uniformity in the base and
source width before specializing $B=b^\ell$ or using the actual word
reversals. Setting the source defects to zero proves the two output
chains.

## 5. Width domains, iteration, and the relationship to previous lifts

Every displayed segment is a valid digit word: the original four
words, their complements, a zero, or a maximum digit. The constructed
phase lengths are exactly $N,N+1,N+1,N+2$. Their values therefore
lie in the prescribed half-open ranges even if their leading digits
are zero.

The first equation $\Delta_0=0$ says that the first central expression
is the displayed phase-1 word, so it is in its width domain. The next
equation gives the displayed phase-2 word with width $N+1$. The third
does the same for phase 3 with width $N+2$. Finally $\Delta_3=0$
gives the valid width-$(N+2)$ word $MV_00$. This sequentially verifies
every domain condition required to use the core maps. A final equality
alone would not have established those intermediate conditions.

Either insertion may therefore be applied again to its own output,
with the full displayed chain as the new source. Under any sequence
of $n$ choices, the core widths obey

$$\ell_{n+1}=5\ell_n+7,\qquad
4\ell_n+7=5^n(4\ell_0+7).                                 \tag{8}$$

This produces unbounded widths from each existing source. It does not
prove that different choice histories yield different words. A
compatible outer shell turns any constructed core into the usual
four-phase nonpalindromic shell family, using the previously proved
outer identities and endpoint inequalities. An outer shell remains a
separate hypothesis.

In the notation $a=0\overline F$, $\beta=0\overline W$ of the
[complete grammar](shared-core-grammar.md), the phase-0 words are
$WaMF aMW$ and $W0\beta MF\beta MMW$. In bases 26, 1010, and
1106, these were proved to be primitive representatives outside the
fixed-source palindromic run-lift sublanguage. The present theorem
extends their **membership** to every valid source chain. It does not
extend the special complete grammar, its primitive classification, or
its sublanguage-count formula to every base.

## 6. Discovery, exact checks, and independent validation

The initial bounded probe applied both candidate formulas to all 71
source chains archived by the run-lift audit, across 13 bases. All 142
returned successfully. That observation suggested the theorem but did
not prove it. Recognizing the four intermediate words led to (6)--(7),
which replace the finite observation with a uniform algebraic proof.

```sh
python3 scripts/certify_universal_core_insertions.py
python3 scripts/validate_universal_core_insertions.py
python3 scripts/review_universal_core_insertions.py
python3 -m unittest discover -s tests -p 'test_universal_core_insertions.py' -v
```

The [generator](../scripts/certify_universal_core_insertions.py) has its
own ten-variable sparse polynomial implementation. It constructs values,
reversals, and width powers from the literal segments using (3), then
checks all eight residual identities (6)--(7) exactly. It does not
mutate or reuse the variable configuration of the earlier six-variable
polynomial implementation. Each source chain and each constructed
chain is also checked by integer arithmetic, for 568 constructed
phase transitions.

The [independent validator](../scripts/validate_universal_core_insertions.py)
imports neither the constructor nor its polynomial implementation. It
uses the explicit tables in Sections 3--4 and a different sparse
univariate encoding of ten variables, with radix 16. Every intermediate
multidegree is tracked; the largest variable degrees are
$(9,5,1,1,1,1,1,1,1,1)$, all below 16, so monomials cannot collide.
It independently verifies all eight unrestricted residual identities.

On all 142 archived chains it also checks 1136 actual-word value and
reversal formulas, every width, and all 568 phase transitions using
direct column arithmetic. The shifted first/third operations explicitly
handle the top subtraction; the second/fourth operations explicitly
start with carry one. Thus this check uses a different arithmetic route
from the generator's whole-integer equations.

A separate [word-table review](../scripts/review_universal_core_insertions.py)
independently transcribes the word tokens and expands them by positional
sums. It verifies all 16 unrestricted value/reversal identities and all
eight width identities against the explicit tables, then reviews the
domain argument. Its [review artifact](../results/universal_core_insertion_review.json)
reports no issues. Five focused tests check both residual audits, the
literal base-26 words and their phases, rejection of a corrupted
intermediate, mixed insertion iteration, and isolation from the earlier
six-variable polynomial implementation.

The [construction archive](../results/universal_core_insertions.json)
and [validation record](../results/universal_core_insertion_validation.json)
retain every phase word and the relevant source hashes. No wider base
search was performed. The theorem rests on the identities and width
argument; the finite checks bind those formulas to their implementation.
