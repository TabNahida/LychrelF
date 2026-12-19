# An inverse theorem and unique normal form for universal lift B

The [universal block lifts](universal-core-lifts.md) preserve an exact
two-core-map return. For lift B, the converse also holds: a failed core
cannot become successful through the lift. Moreover, every digit word
has a unique primitive core for this operation. The normal form can be
computed in linear time using an ordinary word-period algorithm.

These are statements about the precise lift-B operation. They do not
claim a common normal form under every possible core transformation or
classify the accepting bases. No novelty claim is made.

## 1. Definition and converse theorem

Words retain their stated widths, including leading zeros. Fix $b\ge2$
and put $M=b-1$. Let $\overline W$ denote digitwise complement to $M$.
For any word $W$ and integer $n\ge0$, define

$$
\mathcal B_n(W)=(W00\overline WMM)^nW.                    \tag{1}
$$

Write $\mathcal C_b(W)$ for the exact return condition: both core-map
applications are defined at the specified widths and the result is
$MW0$. Then

$$
\boxed{\mathcal C_b(\mathcal B_n(W))
       \quad\Longleftrightarrow\quad\mathcal C_b(W).}     \tag{2}
$$

The forward-preservation direction was proved earlier. The reverse
direction requires checking the intermediate width domains; an equality
of final formal expressions alone would not suffice. The argument below
checks those domains before each use of reversal.

For the normal-form argument it is convenient to allow a word of width
zero temporarily. It never satisfies $\mathcal C_b$: for the empty word,
$z=b-2$ and $f=2b-3$. The latter already exceeds its width-one range
when $b\ge3$. At $b=2$, the second central value is 2 and its image
is 4, while the required return value is 2. Thus no accepted nonempty
core will reduce to the empty word.

## 2. Exact scaling of the four intermediate expressions

Let $\ell=|W|$, $B=b^\ell$, $w=\operatorname{val}(W)$, and define

$$
\begin{aligned}
r&=b^{2\ell+4}=b^4B^2, & T&=r-b^2B,\\
S&=1+r+\cdots+r^{n-1}, & a&=1+TS,\\
C&=b^2B^2-B, & D&=b^3B^2-bB.
\end{aligned}                                                    \tag{3}
$$

For $n=0$, set $S=0$. In every case $a>0$. Write $x$ for the value
of $X=\mathcal B_n(W)$, whose width is $d=\ell+n(2\ell+4)$.
Using the block and reversal formulas for lift B gives

$$
x=aw+CS,\qquad R_d(x)=aR_\ell(w)+TS.                     \tag{4}
$$

Define the source expressions in their natural order:

$$
\begin{aligned}
z&=w+bR_\ell(w)+b-1-B,\\
f&=z+1+R_{\ell+1}(z),\\
y&=f+bR_{\ell+1}(f)+b-1-bB,\\
g&=y+1+R_{\ell+2}(y).
\end{aligned}                                                    \tag{5}
$$

A line using reversal is used only once its argument fits that stated
width. Denote the corresponding expressions for $X$ by $z_X,f_X,y_X,g_X$.
Successive substitution gives

$$
\boxed{
z_X=az+TS,\quad f_X=af+DS,\quad
y_X=ay+TS,\quad g_X=ag+TS.}                              \tag{6}
$$

The necessary reversal identities at the intermediate stages are

$$
\begin{aligned}
R_{d+1}(z_X)&=aR_{\ell+1}(z)+DS,\\
R_{d+1}(f_X)&=aR_{\ell+1}(f)+TS,\\
R_{d+2}(y_X)&=aR_{\ell+2}(y)+TS.
\end{aligned}                                                    \tag{7}
$$

They follow from the valid fixed-width words

$$
(ZM\overline Z0)^nZ,\quad
(F0\overline FM)^nF,\quad
(Y\overline Y)^nY,
$$

respectively. Their widths agree with $d+1,d+1,d+2$.
The values $z_X=a(z+1)-1$ and $y_X=a(y+1)-1$ also show the
importance of retaining the additive term $TS=a-1$.

## 3. Domain reflection and return-defect scaling

Every width-$\ell$ input has $z\le bB-2$, because both $w$ and its
reversal are at most $B-1$. Thus the only possible failure of its first
central domain is $z<0$. Equation (6) and $a\ge1$ give

$$
z_X\ge0\quad\Longleftrightarrow\quad z\ge0.
$$

When $z\ge0$, the first word in (7) supplies the upper width bound
for $z_X$ and justifies its reversal. At this point $f\ge1$, and

$$
f_X-b^{d+1}=a(f-bB).                                    \tag{8}
$$

Consequently $f_X$ has the required width if and only if $f$ does.
After this condition holds, the same elementary maximum calculation
gives $y\le b^2B-2$. Its lower bound is again reflected exactly:
$y_X\ge0$ if and only if $y\ge0$. A valid $Y$ makes the third word
in (7) valid, so the second central reversal is now justified.

Finally $g\ge1$, and the second image-width test is reflected by

$$
g_X-b^{d+2}=a(g-b^2B).                                  \tag{9}
$$

Equations (8)--(9) follow using $r^n=1+(r-1)S$ and

$$
TbB+D=bB(r-1),\qquad T(b^2B+1)=b^2B(r-1).
$$

Let $E(w)=(b-1)bB+bw$ and $E(x)=(b-1)b^{d+1}+bx$ be the required
return values. Equation (4) gives $E(x)=aE(w)+TS$. Therefore

$$
\boxed{g_X-E(x)=a\bigl(g-E(w)\bigr).}                    \tag{10}
$$

Since $a>0$, the return equality holds on one side exactly when it
holds on the other. The preceding domain argument establishes (2),
including every intermediate failure case.

In particular, sweeping a lift parameter on unsuccessful source cores
cannot discover an accepting base. A successful lifted word can always
be replaced by its strictly shorter source when $n\ge1$.

## 4. Alternating powers explain composition

Append two zeros and set $S_W=W00$. Equation (1) becomes

$$
\mathcal B_n(W)00=(S_W\overline {S_W})^nS_W.               \tag{11}
$$

This is an odd alternating power with exponent $2n+1$. Alternating
an odd number of copies ends with the original orientation. Thus
composing two such powers multiplies their odd exponents:

$$
\boxed{\mathcal B_m(\mathcal B_n(W))
       =\mathcal B_{2mn+m+n}(W).}                        \tag{12}
$$

For example, two successive single-block lifts equal one four-block
lift. All lift-B compositions on a fixed source commute by (12).
Their widths satisfy

$$
|\mathcal B_n(W)|+2=(2n+1)(|W|+2).                       \tag{13}
$$

This identifies the redundant odd-factor directions in a search that
repeatedly applies the universal construction.

## 5. A unique primitive root

For an arbitrary word $W$, form the ordinary word

$$
D_W=(W00)\,\overline{(W00)}.
$$

Let $P$ be its unique shortest ordinary word root, so $D_W=P^q$ and
$P$ is not itself a proper whole-word power. Let $m=|W|+2$. A cyclic
shift of $D_W$ by $m$ complements every digit. This shift cannot fix
$D_W$, because $W00$ and its complement have different final two digits.

If $q$ were even, $m$ would be a multiple of $|P|$, and that shift
would fix $D_W$, a contradiction. Hence $q$ is odd and $|P|$ is even.
The shift by $m=q|P|/2$ is a shift by $|P|/2$ modulo $|P|$.
It follows that

$$
P=U\overline U,\qquad W00=(U\overline U)^{(q-1)/2}U.      \tag{14}
$$

Because $W00$ ends in two zeros, $U$ does too. A one-digit $U$
would make its last two alternating digits $M,0$, so $|U|\ge2$.
Write $U=W_0\,00$. Then

$$
\boxed{W=\mathcal B_{(q-1)/2}(W_0).}                     \tag{15}
$$

The unique ordinary primitive root $P$ determines $U$, $W_0$, and
$q$ uniquely. Thus (15) is the unique lift-B primitive normal form.
Any sequence of inverse lift-B reductions terminates at the same $W_0$;
(12) shows how the removed exponents combine. The primitive-root
algorithm for an ordinary word, implemented with a prefix-function
array, computes this normal form in $O(|W|)$ digit operations.

By (2), $W$ returns if and only if $W_0$ returns. If $W$ returns,
$W_0$ cannot be empty, by Section 1. Consequently the shortest accepting
core in any base must be primitive under lift B. This restriction is
useful before testing the long word and requires no carry-graph search.

The uniqueness claim concerns lift B only. Lift A and other core maps
are not included in this normal form.

## 6. Validation, including failed source cores

The script [core_lift_normal_form.py](../scripts/core_lift_normal_form.py)
and [result record](../results/core_lift_normal_form.json) check every
word of widths zero through three in bases two through ten: 3,471 source
words in total. For each source they check $n=1,2,3$, giving 10,413
converse and domain comparisons. Rejected sources are retained:

| Source outcome | Lift comparisons |
| --- | ---: |
| First central domain fails | 771 |
| First image domain fails | 4,440 |
| Second image domain fails | 2,391 |
| Valid domains but return equality fails | 2,805 |
| Exact return | 6 |

All failure stages agree exactly before and after lifting. There are
5,202 checks of the return-defect factor in (10), 10,413 primitive-root
checks, and 3,471 composition checks of
$\mathcal B_1(\mathcal B_1(W))=\mathcal B_4(W)$.
These finite checks audit the implementation. Sections 2--5 establish
the unrestricted converse, composition law, and uniqueness.

```bash
python3 scripts/core_lift_normal_form.py
```
