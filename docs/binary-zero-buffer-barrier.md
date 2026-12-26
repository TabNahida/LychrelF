# A conditional zero-buffer barrier for the binary normal form

**English** · [简体中文](binary-zero-buffer-barrier.zh-CN.md) · [Topic index](topics.md)

## 1. Result and scope

The [three-cluster normal-form theorem](binary-three-cluster-normal-form.md)
leaves a hypothetical binary overflow-pair tail of the form

```math
D A D A D^2 A^{c_0}\;D A D A D^2 A^{c_1}\cdots,
\qquad c_i\ge4,
```

where $A=01$, $D=11$, and the two symbols in a pair record numeral-length
overflows during two additions. Its forced first-cluster exterior blocks
at width eight are low $6$ and high $192$. The present result explains
what follows **if those particular prefixes extend inward by zeroes**.
It does not prove that they must do so.

**Zero-buffer theorem.** Let $m\ge16$, and let a positive binary integer
$n$ have length at least $2m$. Suppose its least significant $m$ bits
represent $6$, and its most significant $m$ bits represent
$3\cdot2^{m-2}$. No restriction is imposed on the intervening digits.
Set

```math
q=\left\lfloor\frac{m-14}{2}\right\rfloor.
```

Then the next $6+q$ overflow pairs are exactly

```math
D A D A D^2 A^q.\qquad\text{(1)}
```

Thus, if this integer occurs at the first-singleton start of a normalized
returning cluster segment, its double-cluster gap obeys

```math
c\ge\max\left(4,\left\lfloor\frac{m-14}{2}\right\rfloor\right).\qquad\text{(2)}
```

The bound is sufficient; no optimality is claimed. This is a conditional
all-width theorem proved below, not an extrapolation from a finite search.
It supplies no full exclusion of the normalized language and no Lychrel
number. In fact, the empty-middle examples in Section 7 reach a palindrome
after one addition despite satisfying the theorem.

## 2. Positive finite radial words

Both endpoint words will be read from the exterior inward. Represent
their bits by nonnegative integers $x,z$, so the $`i`$th bit of each integer
is the digit at radial depth $i$. For the high endpoint the usual
most-significant-first block is therefore $R_p(z)$, where $R_p$ reverses
exactly $p$ bits. Define the terminating dyadic map

```math
F(a)=\sum_{i\ge0} a_i2^{-i-1}.
\qquad\text{(3)}
```

The choice of the terminating expansion is essential: an eventually-one
alternative expansion would describe different radial digits. For a
finite integer word, $F(a)=R_p(a)/2^p$ whenever $`a<2^p`$.

For finite words $x,z$ with $z$ odd, define the **formal positive shadow**
by

```math
x'=x+z,\qquad \delta=[F(x)+F(z)\ge1],\qquad
F(z')=\frac{F(x)+F(z)}{2^\delta}.\qquad\text{(4)}
```

The right side is a terminating dyadic fraction in $`[1/2,1)`$, and so it
defines a unique finite odd $z'$. Equation (4) is the exterior arithmetic
with eventually-zero tails and a zero deep carry. It defines a coherent
formal trajectory. It is not an actual integer with two infinite tails,
and compatibility of its finite prefixes is not an existence proof for
an actual infinite reverse-and-add trajectory. This positive shadow also
differs from the negative exterior $(-6,-3)$ in the
[isolated-pulse result](binary-single-extra-overflow.md).

Starting at $(6,3)$, direct applications of (4) give:

| Addition | Source $(x,z)$ | Overflow | Target $(x',z')$ |
| ---: | --- | ---: | --- |
| 0 | $(6,3)$ | 1 | $(9,9)$ |
| 1 | $(9,9)$ | 1 | $(18,9)$ |
| 2 | $(18,9)$ | 0 | $(27,27)$ |
| 3 | $(27,27)$ | 1 | $(54,27)$ |
| 4 | $(54,27)$ | 1 | $(81,69)$ |
| 5 | $(81,69)$ | 1 | $(150,105)$ |
| 6 | $(150,105)$ | 0 | $(255,255)$ |
| 7 | $(255,255)$ | 1 | $(510,255)$ |
| 8 | $(510,255)$ | 1 | $(765,765)$ |
| 9 | $(765,765)$ | 1 | $(1530,765)$ |
| 10 | $(1530,765)$ | 1 | $(2295,3825)$ |
| 11 | $(2295,3825)$ | 1 | $(6120,765)$ |
| 12 | $(6120,765)$ | 0 | $(6885,5355)$ |
| 13 | $(6885,5355)$ | 1 | $(12240,765)$ |
| 14 | $(12240,765)$ | 0 | $(13005,11475)$ |
| 15 | $(13005,11475)$ | 1 | $(24480,765)$ |
| 16 | $(24480,765)$ | 0 | $(25245,23715)$ |
| 17 | $(25245,23715)$ | 1 | $(48960,765)$ |

The six-pair prefix is $DADADD$, followed here by three $A$ pairs.
The next section proves that all subsequent pairs are $A$.

## 3. An all-index ordinary-pair shadow recurrence

For every integer $r\ge4$, put

```math
Z_r=3(2^r-1),\qquad X_r=2^{r-2}Z_r,\qquad
U_r=(X_r,Z_r),\qquad V_r=(2X_r,Z_r).\qquad\text{(5)}
```

We prove the exact two-pair recurrence

```math
U_r\xrightarrow{A}V_r\xrightarrow{A}U_{r+1}.\qquad\text{(6)}
```

Let

```math
\begin{aligned}
P_r&=X_r+Z_r=3\cdot2^{2r-2}+9\cdot2^{r-2}-3,\\
Q_r&=X_r-Z_r=3\cdot2^{2r-2}-15\cdot2^{r-2}+3,\\
R_r&=2X_r+Z_r=3\cdot2^{2r-1}+3\cdot2^{r-1}-3,\\
S_r&=3\cdot2^{2r-1}-3\cdot2^r+3.
\end{aligned}\qquad\text{(7)}
```

Their ordinary most-significant-first words are:

```math
\begin{aligned}
P_r&=11\,0^{r-4}\,1\,000\,1^{r-4}\,01,\\
Q_r&=10\,1^{r-4}\,000\,1\,0^{r-4}\,11,\\
R_r&=11\,0^{r-2}\,1\,0\,1^{r-3}\,01,\\
S_r&=10\,1^{r-3}\,0\,1\,0^{r-2}\,11.
\end{aligned}\qquad\text{(8)}
```

Runs of length zero are empty, so these identities include $r=4$.
The first two words have width $2r$; the last two have width $2r+1$.
They visibly give

```math
R_{2r}(P_r)=Q_r,\qquad R_{2r+1}(R_r)=S_r.\qquad\text{(9)}
```

For clarity, one can derive all coefficients in (7) by concatenating the
runs in (8): appending a zero run of length $a r+b$ multiplies a word
value by $2^b u^a$, where $u=2^r$; appending a one run also adds
$2^b u^a-1$. The resulting polynomials are

```math
\begin{array}{c|l}
P&\tfrac34u^2+\tfrac94u-3\\
Q&\tfrac34u^2-\tfrac{15}4u+3\\
R&\tfrac32u^2+\tfrac32u-3\\
S&\tfrac32u^2-3u+3.
\end{array}\qquad\text{(10)}
```

This is also the validator's independent symbolic calculation, performed
with exact rational Laurent polynomials rather than a list of sampled
indices.

The word for $Z_r$ is $`10\,1^{r-2}\,01`$. Reversing its digits and summing
the finite geometric progression gives

```math
f_r:=F(Z_r)=\frac34-\frac3{2^{r+2}},\qquad
F(X_r)=2^{2-r}f_r.\qquad\text{(11)}
```

Equations (7)--(9) imply

```math
\begin{aligned}
F(Q_r)&=\frac{P_r}{2^{2r}}
 =\frac34+\frac9{2^{r+2}}-\frac3{2^{2r}}
 =F(X_r)+f_r,\\
F(P_r)&=\frac{Q_r}{2^{2r}}
 =\frac34-\frac{15}{2^{r+2}}+\frac3{2^{2r}},\\
F(P_r)+F(Q_r)&=2f_r=\frac32-\frac3{2^{r+1}}.
\end{aligned}\qquad\text{(12)}
```

Since $r\ge4$, the first total is at most $`57/64<1`$, while the final
total is at least $`45/32>1`$. The low-word sums are
$`X_r+Z_r=P_r`$ and $`P_r+Q_r=2X_r`$. Thus (4) gives

```math
U_r\xrightarrow{0}(P_r,Q_r)\xrightarrow{1}V_r.\qquad\text{(13)}
```

Similarly,

```math
\begin{aligned}
F(S_r)&=\frac{R_r}{2^{2r+1}}
 =\frac34+\frac3{2^{r+2}}-\frac3{2^{2r+1}}
 =F(2X_r)+f_r,\\
F(R_r)&=\frac{S_r}{2^{2r+1}}
 =\frac34-\frac3{2^{r+1}}+\frac3{2^{2r+1}},\\
F(R_r)+F(S_r)&=2f_{r+1}=\frac32-\frac3{2^{r+2}}.
\end{aligned}\qquad\text{(14)}
```

The first total is at most $`51/64<1`$; the final total is at least
$`93/64>1`$. Also $`R_r+S_r=X_{r+1}`$. Hence

```math
V_r\xrightarrow{0}(R_r,S_r)\xrightarrow{1}U_{r+1},\qquad\text{(15)}
```

which proves (6). The table reaches $U_8=(48960,765)$, so the entire
formal shadow has pair word $DADADD A^\infty$.

The guard $r\ge4$ cannot simply be removed. At $r=3$ the same definition
gives $U_3=(42,21)$, whose next raw overflows are $0111$, with successive
targets $(63,63),(126,63),(189,189),(378,189)$. This preserved negative
control refutes the proposed extension of (6) to $r=3$.

## 4. Coupling to arbitrary finite middles

**One-step coupling lemma.** Suppose an actual integer has disjoint
endpoint blocks of width $p$ equal to low $x$ and high $R_p(z)$, with

```math
0\le x,z<2^{p-1},\qquad z\text{ odd}.\qquad\text{(16)}
```

Let $(x',z')$, with overflow $\delta$, be the shadow step (4). Then the
actual step has the same overflow for every possible carry from the
middle. Its endpoint words agree with the shadow to common radial width
$p$ if $\delta=1$, and to width $p-1$ if $\delta=0$.

To prove this, use the exact local high sum

```math
S=R_p(x)+R_p(z),\qquad S+h,\quad h\in\{0,1\}.\qquad\text{(17)}
```

The inner known bit of both blocks is zero by (16), so both reversals
are even. Thus $S$ is even. Its overflow threshold is $2^p$, also even,
and adding $h$ cannot change which side of that threshold $S$ lies on.
The low block has sum $`x+z<2^p`$, independently of $h$.

If $\delta=1$, the new high block is

```math
\left\lfloor\frac{S+h}{2}\right\rfloor=S/2,
```

so the entire width $p$ is unaffected by the middle carry. If $\delta=0$,
the new width-$`p`$ high block is $S+h$, whose final bit can depend on $h$.
Discarding that bit gives

```math
\left\lfloor\frac{S+h}{2}\right\rfloor=S/2.
```

At common width $p-1$, both the high word and the truncated low word
therefore agree with (4). This proves the lemma without assuming that
the actual interior carry is zero. The blocks remain disjoint because
the integer length never decreases while the retained width never
increases.

Both qualifications matter. Without the inner zero guard, $p=2,x=2,z=1$
has $S=3$, and carries $h=0,1$ give different overflows. With the guard
but without dropping one bit after a nonoverflow, $p=3,x=0,z=1$ gives
new high radial words $1$ and $5$ for the two carries. They agree only
after truncation to two bits. These controls are saved by the validator.

## 5. Precision bookkeeping and proof of the barrier

At the start of the theorem, the shadow is $(6,3)$ with common radial
width $m$. After $a$ already-coupled nonoverflows, the guaranteed width
is $p=m-a$. A row of the shadow table whose largest source word has bit
length $b$ satisfies (16) whenever $m\ge b+1+a$.

For the first twelve additions, these successive sufficient lower bounds
on $m$ are

```math
4,5,6,7,8,9,10,11,12,13,14,15.\qquad\text{(18)}
```

There are two nonoverflows in this prefix. Thus $m\ge15$ couples all six
pairs and leaves common precision $m-2$ at $(6120,765)$.

Index the following ordinary pairs by $j=0,1,2,\ldots$. Both the source
of the first raw step and its intermediate target have maximum word
bit length

```math
b_j=13+j.\qquad\text{(19)}
```

For $j=0,1,2$ this is read directly from the last six rows of the table.
For $j=3+2k$, the pair starts at $U_{8+k}$, whose low word has length
$2(8+k)=13+j$; $P_{8+k}$ and $Q_{8+k}$ have that same length. For
$j=4+2k$ it starts at $V_{8+k}$, with length $2(8+k)+1=13+j$; the two
intermediate words have that length too. This proves (19) for all $j$.

Before pair $j$, if all preceding pairs have been coupled, the common
precision is $p=m-2-j$. Its first raw step is therefore forced to be a
nonoverflow when

```math
m-2-j\ge14+j,\quad\text{or}\quad m\ge16+2j.\qquad\text{(20)}
```

Coupling its second raw step as well uses precision $p-1$ and requires

```math
m\ge17+2j.\qquad\text{(21)}
```

For the final pair whose label we need, full second-step coupling is
unnecessary. A binary integer with even low digit has an odd low digit
after one addition; the next addition then necessarily overflows because
its high and low digits are both one. Thus every pair's second overflow
is compulsory.

To force $q\ge1$ ordinary pairs, couple both steps of the first $q-1$,
then only predict the first step of pair $q-1$. For the complete earlier
pairs, (21) requires at most $m\ge13+2q$; the final first step in (20)
requires $m\ge14+2q$. This last bound dominates the prefix requirement
when $q\ge1$. Choosing $q=\lfloor(m-14)/2\rfloor$ proves (1), including
its first case $m=16,q=1$.

## 6. What the theorem implies, and the failed stronger invariant

If normalized first-singleton starts have zero-buffer depths $m_i$ along
a subsequence tending to infinity, their corresponding double gaps
$c_i$ tend to infinity along that subsequence by (2). If the zero-buffer
depths tend to infinity at **all** sufficiently late normalized starts,
then $c_i\to\infty$ for the whole sequence.

Under that stronger conditional hypothesis, optional overflows have
density zero. A complete cluster segment has $6+c_i$ pairs and only
four optional overflows. The average number of pairs per completed
segment tends to infinity when $c_i\to\infty$, so four times the number
of segments divided by the number of pairs tends to zero. A partial
segment contributes at most four extra optional overflows. Since every
pair contributes its one compulsory overflow, the numeral length then
satisfies $\ell_t/t\to1/2$.

None of those conditional hypotheses is established for the remaining
normalized language. The earlier width-eight common prefix alone does
not give $m\ge16$, much less growing $m_i$.

An attempted stronger invariant was motivated by the ordinary-pair
shadow at some phases: perhaps all first-cluster states satisfy a
doubled-palindrome relation

```math
X\equiv2R_w(Y)\pmod{2^w}.\qquad\text{(22)}
```

The already-saved sparse product graphs refute (22) as a finite-graph
invariant. For each width, use only retained states with control phase
$(0,0)$ and write $d=(X-2R_w(Y))\bmod2^w$:

| Width | Phase-zero states | States with $d=0$ | Minimum $v_2(d)$ for $d\ne0$ |
| ---: | ---: | ---: | ---: |
| 15 | 236 | 32 | 8 |
| 16 | 436 | 47 | 8 |
| 17 | 779 | 71 | 8 |
| 18 | 1,404 | 101 | 8 |
| 19 | 2,558 | 149 | 8 |

One width-15 witness is $(X,Y)=(5894,24635)$, for which
$R_{15}(Y)=28163$ and $d=15104=2^8\cdot59$. The certificate preserves
a witness at every listed width. These finite states need not extend to
actual infinite trajectories; the counterexamples refute this proposed
finite-graph argument, not a theorem restricted to actual trajectories.
They also supply no evidence that the common precision is increasing.

The frozen sparse search completed width 19 and stopped before width 20
because 283,728 candidates exceeded its 200,000-candidate cap. No cap was
raised in the present work. Earlier exploratory fixed-period exclusions
for some individual gaps remain as described in the historical overflow
schedule records; they neither establish (22) nor replace an all-gap
argument.

## 7. Palindrome control and reproducibility

The exterior condition alone is compatible with immediate palindrome
formation. With an empty middle, define

```math
n_m=3\cdot2^{2m-2}+6,\qquad m\ge16.
```

Its two width-$`m`$ blocks have precisely the theorem's values. Direct
reversal gives

```math
n_m+R(n_m)=9\bigl(2^{2m-3}+1\bigr),\qquad\text{(23)}
```

whose binary word is $`1001\,0^{2m-7}\,1001`$, a palindrome. The theorem
concerns the continued arithmetic iteration even when a palindrome has
already occurred. It therefore cannot be used as a nonpalindromicity
certificate.

The new producer and independent validator record:

- Exact symbolic word and radial-fraction identities for every $r\ge4$.
- Extra numerical checks for $r=4,\ldots,64,128,256,512$, plus the failed
  $r=3$ extension.
- All 21,844 local cases at widths 2 through 8, covering every allowed
  $x,z$ and both incoming high carries, plus the two guard controls.
- Direct integer iteration for 882 specified middles: buffer widths
  $16,17,18,24,40,80$; middle lengths 0 through 10; all middle values
  through length 6; and values $0,1,\lfloor2^k/3\rfloor,2^{k-1},2^k-1$
  for each larger length $k$. Every palindrome encountered is recorded,
  including the immediate-palindrome examples (23).
- Recalculation of the failed invariant on the frozen width-15--19
  frontiers, without extending those searches.

The validator imports no producer or package arithmetic. It reconstructs
run words as Laurent polynomials, checks their reversal identities and
coefficient bounds on $u\ge16$, uses separate string/bit arithmetic for
finite trajectories, and verifies source hashes. The all-width coupling
lemma and precision induction are mathematical arguments in Sections 4
and 5; exhaustive small-width checks support those arguments but are not
substitutes for them. The symbolic arithmetic audit is likewise not a
formal proof-assistant verification of this entire document.

```bash
python3 scripts/certify_binary_zero_buffer.py
python3 scripts/validate_binary_zero_buffer.py
python3 -m unittest tests.test_binary_zero_buffer
```

Artifacts are `results/binary_zero_buffer_certificate.json` and
`results/binary_zero_buffer_validation.json`. All files in earlier proof
packages remain unchanged. The next missing structural step is to prove
or refute a mechanism forcing deeper zero buffers at normalized recurrent
starts, or to find a different invariant that controls starts which stay
away from this positive shadow.
