# Last-digit-one plateaus: exact compression and an unbounded carry obstruction

**English** · [简体中文](one-digit-plateaus.zh-CN.md) · [Topic index](topics.md)

## 1. Results and limits

This investigation gives an exact recurrence for every fixed-width core
ending in digit one, including an exact carry correction to a tempting
binomial approximation. It also proves a finite-boundary obstruction in
each of the fixed bases 14 and 1634: among normalized cores with two
normalized predecessors, arbitrarily long identical outer boundaries
can have different next last digits. The proof uses finite carry paths
with a closed loop, independently audited column by column.

The obstruction is about the complete second-image language, not about
reachability from the particular seed `021`. It does not prove an
infinite orbit, a new core cycle, or a Lychrel number. The base-1634
`021` trajectory remains unresolved at the previously explored 8190
maps. We have analyzed exactly that prefix without increasing its cap.

An informative negative finding is that every one of those 8190
plateau decisions is settled by the outermost pair of the compressed
word. Its long duration is not explained by an ever longer critical
carry chain in that particular continuation test. Interior carries
still affect the subsequent boundary digits.

Digit words in this document are most significant first unless a
least-first coefficient or pair convention is explicitly stated.
Leading zeros and the stated widths are part of every definition.

## 2. Exact compressed map

Recall the raw core map, for a width-$`n`$ word $W$:

```math
Z=W+bR_n(W)+b-1-b^n,\qquad F(W)=Z+R_{n+1}(Z)+1.
\qquad\text{(1)}
```

Here $R_n$ reverses exactly $n$ digits, and the raw domain requires
$`0\le Z<b^{n+1}`$ and $`F(W)<b^{n+1}`$. The normalized map removes
exterior pairs $(b-1,0)$ from $F(W)$; it does not otherwise discard
leading zeros.

**Compression theorem.** Let $b\ge3$, let $V$ have fixed width $m\ge0$,
and write $W=bV+1$ at width $n=m+1$. Define

```math
H=V+R_m(V)+1.\qquad\text{(2)}
```

Both raw-domain conditions hold. There is no padding absorption. The
next word ends in one exactly when $`H<b^m`$. In that case

```math
\boxed{V'=H+R_m(H),\qquad F(W)=bV'+1,\qquad |V'|=m+1.}
\qquad\text{(3)}
```

Even if $V'$ has a leading zero, its width is $m+1$. On the other hand,
if $H=b^m+J$ with $`0\le J<b^m`$, then

```math
F(W)=b^{m+1}+b\bigl(J+R_m(J)\bigr)+2.\qquad\text{(4)}
```

This case ends in two and exits the last-digit-one plateau. Exit is
not a failure of this map, nor a claim of subsequent termination.

**Derivation.** Fixed-width reversal gives
$`R_{m+1}(bV+1)=b^m+R_m(V)`$, so substitution in (1) cancels the
$b^{m+1}$ terms and yields $Z=bH$. The bound
$1\le H\le2b^m-1$ makes $Z$ a legal word of width $m+2$ whose
leading digit is zero or one and whose last digit is zero. Therefore
the last digit of $F$ is respectively one or two, with no carry at
that column when $b\ge3$. Its highest column is at most two, so
there is no overflow. Its positive last digit forbids normalization.
If $`H<b^m`$, then $`R_{m+2}(bH)=bR_m(H)`$, giving (3). Otherwise
$`R_{m+2}(bH)=1+bR_m(J)`$, giving (4). This also covers $m=0$:
$W=1$ maps to the two-digit word `12`.

These formulas are fixed-width core identities. They do not identify
the compressed process with canonical ordinary reverse-and-add,
which would discard the leading zeros used here.

## 3. Exact continuation criterion and carry penetration

The plateau test can be written without performing either full sum:

```math
H<b^m
\iff V+R_m(V)<b^m-1
\iff V<\mathrm{comp}_m(R_m(V)).
\qquad\text{(5)}
```

Read opposite digit pairs of $V$ from its outside toward its center.
The first pair whose sum differs from $b-1$ decides the result:

* sum below $b-1$: the plateau continues;
* sum above $b-1$: the plateau exits;
* every sum equals $b-1$: the plateau exits, because of the increment.

One proof is the fixed-width lexicographic comparison in (5).
Equivalently, a column sum below, equal to, or above $b-1$ kills,
propagates, or generates a carry. The pair sums are symmetric, so the
first decisive pair seen from outside controls the terminal carry.
An odd middle digit counts twice. An empty $V$ has no decisive pair
and belongs to the equality/exit case.

The implementation records the zero-based depth of this first
decisive pair in $V$. This differs by one from the corresponding
folded depth in the original word $W=bV+1$.

## 4. What the no-carry polynomial predicts

For `021`, the compressed initial word is $V_0=2$ at width two.
Represent its digits by a least-first polynomial $P_0(x)=2$, with a
stored zero coefficient at $x^1$. Until any carry occurs in either
compressed addition, the exact polynomial recurrence is

```math
P_{t+1}(x)=2(1+x)P_t(x)+1+x^{t+1}.\qquad\text{(6)}
```

The first terms are

```math
P_0=2,\quad P_1=5+5x,\quad P_2=11+20x+11x^2,
```

always stored at width $t+2$. The formal recurrence continues to
make sense after carrying starts, but then it is no longer the digit
polynomial. Its two nonzero edge coefficients are
$3\cdot2^t-1$ (the two edges coincide at $t=0$), and

```math
P_t(1)=\frac{8\cdot4^t-2}{3}.\qquad\text{(7)}
```

Equation (7) follows from $`P_{t+1}(1)=4P_t(1)+2`$ and $P_0(1)=2$.
For $t\ge1$, applying (6) to either edge gives the stated edge
formula. Symmetry gives the other edge. Because all uncarried
coefficients are nonnegative, the first $t\ge1$ at which the maximum
formal coefficient is at least $b$ is the first output step at which
one of the two actual additions carries. A carry in the first sum
cannot be hidden while every uncarried final coefficient is below $b$.

This short binomial-looking prefix is not an infinite self-similar
solution. For base 1634 the first carry is already at output step six.

## 5. Exact carry-forced polynomial recurrence

Let $P$ be the current compressed digit polynomial of width $m$.
For a continuing step, let $C$ be the polynomial of internal carries
from $P+R_m(P)+1$, and let $D$ contain all outgoing carries from the
second addition $H+R_m(H)$:

```math
C=c_1+c_2x+\cdots+c_{m-1}x^{m-2},\qquad
D=d_1+d_2x+\cdots+d_mx^{m-1}.
```

The final first carry is $c_m=0$. All these coefficients are bits.
Let $E$ be the previous step's second carry polynomial, stored at
width $m-1$. At the initial `021` word, take $E=0$ at width one.
Define polynomial reversal by
$R_j(A)(x)=x^{j-1}A(1/x)$ using its stated fixed width.

A previous second-addition output has the form

```math
P=G+R_{m-1}(G)+(x-b)E.
```

The uncarried sum $G+R_{m-1}(G)$ is symmetric at width $m-1$.
Reversing the displayed identity at width $m$ therefore gives

```math
R_m(P)=xP+(1-bx)R_{m-1}(E)-x(x-b)E.
\qquad\text{(8)}
```

The initial pair $P=2,E=0,m=2$ also satisfies (8). In the next
first sum,

```math
H=P+R_m(P)+1+(x-b)C,
```

and
$`R_m((x-b)C)=(1-bx)R_{m-1}(C)`$.
Adding $H$ to its reversal and applying its second carries yields

```math
\boxed{\begin{aligned}
P'={}&2(1+x)P+1+x^{m-1}\\
 &+(1-bx)R_{m-1}(2E+C)\\
 &+(x-b)(C+D-2xE).
\end{aligned}}\qquad\text{(9)}
```

This is equality of integer coefficient arrays, including all
leading zeros, not merely equality of their numerical values in
base $b$. It applies to any previous fixed-width reverse-add output
satisfying (8), not only to `021`.

At $x=b$, the last correction vanishes. For the `021` trajectory,
$m=t+2$, so (9) gives the exact scalar recurrence

```math
V_{t+1}=2(b+1)V_t+1+b^{t+1}-(b^2-1)J_t,\qquad
J_t=R_{t+1}(2E+C)(b).
\qquad\text{(10)}
```

For $b\ge4$, $J_t$ is a base-$`b`$ word over digits $0,1,2,3$.
It is the precise carry correction to (6). A proof of indefinitely
continuing `021` would still need control of these carry words or
an invariant that survives their updates. Equation (10) alone does
not give that control.

### 5.1 A carry-driven doubling law at the boundary

There is a smaller exact consequence that explains why an outermost
continuation decision does not make the boundary evolution autonomous.
On a `021` plateau, the most significant compressed digit $e$ is
always zero or one: it is the final carry of the preceding second
addition (and is initially zero). Let $a$ be the least significant
compressed digit and put $A=a+e$. Suppose the current continuation
test is decided at depth zero, so $A\le b-2$.

Let $c$ be the first-addition carry entering its highest column, and
let $d$ be the second-addition carry entering its highest column.
For width $m\ge2$, these are $c_{m-1}$ and $d_{m-1}$. The extreme
digits of $H$ are $A+1$ and $A+c$, with no reduction needed.
Consequently, for $S=2A+1+c$,

```math
a'=S\bmod b,\qquad e'=\left\lfloor\frac{S+d}{b}\right\rfloor.
\qquad\text{(10a)}
```

Since $1\le S\le2b-2$, the next extreme sum satisfies

```math
A'=\begin{cases}
S-(b-1)\lfloor S/b\rfloor,&S\ne b-1,\\
b-1+d,&S=b-1.
\end{cases}\qquad\text{(10b)}
```

Away from the threshold, this is a doubling rule modulo $b-1$ with
the extra bit $c$: $A'\equiv2A+1+c\pmod{b-1}$. The entering
carry $c$ is determined by the interior columns. At the threshold,
the interior carry $d$ matters as well. These identities supply a
precise boundary update, but removing the interior bits would be an
unjustified autonomous-map assumption.

## 6. An arbitrarily deep decision inside the second image language

Let $L_2$ denote the complete language of normalized cores with two
normalized predecessors, as established in
[Repeated normalized image languages](repeated-core-image-languages.md).
It is a necessary condition for being on a normalized cycle, but is
not a characterization of any particular seed's orbit.

**Fixed-base theorem.** For each $`b\in\{14,1634\}`$ and every
$k\ge0$, there are two same-width words $`W_k^-,W_k^+\in L_2`$,
both beginning and ending in one, that have the same first and last

```math
r_k=b+3+2(b+1)k\qquad\text{(11)}
```

digits. Their raw and normalized maps are defined and absorb no
padding, but $F(W_k^-)$ ends in one and $F(W_k^+)$ ends in two.
Consequently no fixed finite boundary window, even together with
the width, decides last-digit-one continuation on all of $L_2$.

Here is an explicit construction. Use folded pairs $(\ell,h)$,
where $\ell$ is the low-side digit and $h$ the high-side digit.
Set

```math
A=(1,1),\quad B=(b-2,b-2),\quad
U=A(BA)^{b/2+1},\quad T=(BA)^{b+1}.
```

Both words start with the folded sequence $UT^k$. Complete the
minus word by the pair $(1,2)$ and the single center digit $b-3$.
Complete the plus word by the pair $(b-1,0)$ and center digit $b-8$.
Their common width is

```math
|W_k^\pm|=2b+9+4(b+1)k=2r_k+3.\qquad\text{(12)}
```

The core pairs in $UT^k$ make the first $r_k-1$ opposite sums of
the compressed word $V$ equal to $b-1$. The next sum is
$`1+1=2<b-1`$ in the minus word and $`(b-1)+1=b>b-1`$ in the plus
word. Thus (5) gives the different next last digits. The common
endpoints are one, so both words are normalized.

### 6.1 Finite membership certificate and induction

It remains to prove membership in $L_2$ for every $k$; testing
several expansions would not suffice. The raw folded NFA state has
the form $`(d,c_L,c_R,q)`$, with delayed input digit $d$, first-layer
carries $`c_L,c_R`$, and a predecessor $L_1$ state $q$. The shared
second-layer carry pair is kept separately. For both certified
bases, the chosen loop anchor is the literal state

```math
r=(1,1,0,(1,1,4)),\qquad (\alpha,\beta)=(0,1).
```

The stored certificate supplies:

1. One exterior padding pair from the raw sentinel to a legitimate
   prefix start, with shared carries $(1,0)$.
2. A path labeled $U$ from that start to $(r,(0,1))$.
3. A path labeled $T$ from $(r,(0,1))$ back to itself.
4. Two paths for the respective final pair and accepting center.

Concatenating the closed path $k$ times proves membership for every
$k\ge0$. The saturation theorem for $L_2$ justifies removing the
initial exterior padding pair. The proof does not require enumerating
the full reachable subset graph in base 1634.

The path lengths and audit sizes are:

| Base | Prefix pairs | Loop pairs | Audited edges, including padding and completions |
| ---: | ---: | ---: | ---: |
| 14 | 17 | 30 | 50 |
| 1634 | 1637 | 3270 | 4910 |

For clarity, the raw-column audit uses the following equations.
Given a source $`(d,c_L,c_R,q)`$ and target $`(x,c'_L,c'_R,q')`$, the
certificate supplies an input high digit $y$ with
$`q'=\delta_{L_1}(q,(d,y))`$. Put $p=x+y$ and verify

```math
z_\ell=p+c_L-bc'_L,\qquad z_h=p+c'_R-bc_R,
```

with both $z$ digits legal. For output pair $(\ell,h)$ and the
shared next carries $(\alpha',\beta')$, verify

```math
S=z_\ell+z_h=\ell-\alpha+b\alpha',\qquad
h=S+\beta'-b\beta.
```

At the raw sentinel, use
$`c'_L=\lfloor(x+b-1)/b\rfloor`$,
$`z_\ell=(x+b-1)\bmod b`$, $`z_h=x+c'_R-1`$, and the initial
$L_1$ state. At the odd center, the supplied $y$ closes the
predecessor's even center and satisfies
$`z_c=2y+c_L-bc_R`$ and $e=2z_c+\alpha-b\beta$.
The independent validator reconstructs all $L_1$ mask transitions
from forward complemented addition columns instead of calling the
production mask or raw-transition routines.

The formulas for $U,T$ and the completions also passed exploratory
checks in other even bases at least eight. That observation is not
used as an all-base theorem: only the two stored fixed-base
certificates establish the result claimed here.

## 7. The existing `021` prefixes under this decomposition

Each count below is the number of completed maps starting at `021`.
A plateau exit includes the final valid map producing last digit
two. It may precede the eventual failure reported in the earlier
[short absorption study](short-absorption-core-dynamics.md).

| Base | First carry output step | First plateau exit | Width on exit, or at cap | Decisive-depth distribution |
| ---: | ---: | ---: | ---: | --- |
| 14 | 2 | 55 | 58 | depth 0: 54; depth 1: 1 |
| 26 | 3 | 5 | 8 | depth 0: 4; depth 1: 1 |
| 170 | 4 | 544 | 547 | depth 0: 544 |
| 326 | 5 | 4542 | 4545 | depth 0: 4541; depth 1: 1 |
| 1010 | 6 | 3758 | 3761 | depth 0: 3757; depth 1: 1 |
| 1106 | 6 | 2589 | 2592 | depth 0: 2588; depth 1: 1 |
| 1634 | 6 | unresolved after 8190 | 8193 | depth 0: 8190 |

The base-1634 terminal word agrees digit for digit with the previous
saved terminal word. This investigation does not extend that search.
Its compressed first and second additions have, respectively,
16,773,236 and 16,770,783 outgoing carry-one columns in the observed
prefix. Those are counts over all columns of all maps, not distinct
states or independent events.

For base 326 the earlier eventual failure was after 4550 valid maps,
eight maps after this first plateau exit. The analogous gaps in bases
1010 and 1106 are nine and ten maps. These examples explain why
plateau exit and termination must remain separate statuses.

## 8. Exploratory routes that did not prove termination

An initial construction used an alternating critical boundary and
changed a central pair. It gave arbitrary-depth examples in $L_1$,
but most stopped satisfying $L_2$ once the boundary grew. Thus the
first-image obstruction was insufficient for the stronger question.
The final certificate above was found by searching inside $L_2$.

The search stored the previous high digit together with the folded
$L_2$ state and imposed each next low digit as $b-1$ minus that
previous high digit. This generates exactly the critical shifted
sums relevant to (5). Exploratory complete graphs had the following
state/edge counts:

| Base | States | Edges |
| ---: | ---: | ---: |
| 4 | 92 | 102 |
| 6 | 122 | 132 |
| 8 | 149 | 159 |
| 10 | 176 | 186 |
| 14 | 230 | 240 |
| 20 | 311 | 321 |
| 24 | 365 | 375 |
| 26 | 392 | 402 |
| 36 | 527 | 537 |
| 50 | 716 | 726 |
| 98 | 1364 | 1374 |
| 326 | 4442 | 4452 |

The base-14 recurrent part contained 54 states and 56 cyclic edges.
The presence of cycles disproved the proposed shortcut of a bounded
critical-prefix depth in the second image language. The base-1634
graph exploration stopped at a 20,000-state cap, with 20,004 stored
edges; it was incomplete. No completeness or absence-of-cycles
conclusion is drawn from that partial graph. These historical graph
counts motivated the construction but are not premises of its proof;
the durable proof certificate is the much smaller explicit path.

An exhaustive low-digit/center completion search in base 1634 was
interrupted once the two explicit completions above were recognized.
No conclusion is based on that interrupted search. Direct completion
verification and the stored paths replace it.

## 9. Reproduction and independent audit

Run from the repository root:

```bash
python3 scripts/probe_one_digit_plateaus.py
python3 scripts/validate_one_digit_plateaus.py
python3 -m unittest tests.test_one_digit_plateaus -v
```

The generator saves summaries in `results/one_digit_plateaus.json`,
full finite-prefix records in `results/one_digit_plateaus.json.gz`,
and the raw NFA paths in
`results/one_digit_plateau_certificates.json.gz`. The audit saves its
source hashes and results in
`results/one_digit_plateau_validation.json`.

The completed audit checks:

* 90,515 complete small last-digit-one words against scalar $F$ and
  an independent complement/two-addition implementation, including
  551 all-critical equality exits and the empty compressed word;
  39,126 eligible words also check the carry-driven boundary update
  (10a)--(10b).
* All 4960 certificate edges and four accepting centers by forward
  carry equations, then 12 expanded words as additional sanity checks.
* All 19,683 saved trajectory maps against the independent complement
  implementation and 682 selected coefficientwise instances of (9).
* Exact agreement with the previously saved base-1634 terminal word,
  and three focused tests covering widths, carries, and the boundary
  obstruction in both certified bases.

The compression and polynomial derivations were also reviewed
independently by a second research agent. The executable audit above,
rather than that review alone, is the reproducible numerical evidence.

The next proof target is narrower than the full second-image
language: constrain the reachable carry words $(E,C,D)$ for `021`,
or find a stronger predecessor/reachability invariant that excludes
the pump families. A fixed boundary window alone cannot settle the
whole second-image language, while the observed base-1634 prefix
does not yet show which additional reachable-state invariant to use.
