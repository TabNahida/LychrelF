# One extra binary overflow: a parameterized exclusion

**English** · [简体中文](binary-single-extra-overflow.zh-CN.md) · [Topic index](topics.md)

## 1. The result and its scope

**Theorem.** For every integer $k\ge0$, an infinite positive binary
reverse-and-add trajectory cannot have the eventually repeating overflow
word

```math
11(01)^k.
```

The conclusion also excludes a returning family with stabilized exterior
digits and this overflow schedule, regardless of its digit return period.
The digit period is not required to equal $2k+2$: arbitrary multiples and
arbitrary infinite local paths are included.

This is an unbounded family of excluded schedules, not a proof that every
binary overflow sequence eventually alternates. It concerns precisely one
optional overflow between consecutive designated pulse phases. The proof
uses a fixed sixteen-state calculation once, followed by an all-width
carry argument. It does not extrapolate a finite search in $k$.

The cases $k=0,1$ are the previously certified schedules `1` and `0111`,
which have empty recurrent exterior graphs at widths three and seven.
Sections 2--7 prove every $k\ge2$ simultaneously.

## 2. Exterior coordinates and a useful carry identity

At width $m$, put $B=2^m$. An exterior state is $(X,Y)$ with
$`0\le X<B`$ and $`B/2\le Y<B`$. Write $R_m$ for reversal of exactly
$m$ bits. An allowed local step has an arbitrary incoming high carry
$`h\in\{0,1\}`$ and satisfies

```math
U=X+R_m(Y),\quad V=Y+R_m(X)+h,
```
```math
X'=U\bmod B,\quad \delta=[V\ge B],\quad
Y'=\lfloor V/2^\delta\rfloor.\qquad\text{(1)}
```

The free carry overapproximates any unspecified middle. Thus excluding
these local paths excludes actual trajectories. The last bit alternates,
and a step from odd $X$ must overflow. At the designated pulse phase of
`11(01)^k`, $X$ is even: any `0` phase fixes which temporal parity is
even. Let $A$ denote the two-step relation `01` on even-low states and
$D$ the relation `11`. One pulse-to-pulse relation is $DA^k$, with
relations composed in chronological order.

For later use, suppose two $m$-bit words have outside-first digit sums
$`s_j\in\{0,1,2\}`$, $`0\le j<m`$. Adding their reversed words gives output
bits $b_j$ and low carries $`c_0=0,c_1,\ldots,c_m`$, so

```math
b_j=s_j+c_j-2c_{j+1}.
```

Define

```math
L=\sum_{j=0}^{m-1}s_j2^{m-1-j},\quad
Q=\sum_{j=0}^{m-1}c_j2^{m-1-j},\quad C=c_m.
```

Multiplying the digit equation by $2^{m-1-j}$ and summing gives the exact
identity

```math
L=R_m(b)+3Q+2C,\qquad\text{(2)}
```

where $`b=\sum_jb_j2^j`$. The terminal term $2C$ must be retained.

## 3. A bound after every compulsory overflow

**Lemma 1.** For $m\ge2$, every step from odd $X$ satisfies

```math
Y'+R_m(X')\ge 3B/4-1.\qquad\text{(3)}
```

**Proof.** Put $u=R_m(X)$ and $v=Y$. Both are at least $B/2$.
Let $z=R_m(X')$. The first outside-first pair sum is two, hence the
first low output bit is zero and the low carry becomes one. If the first
one of the output occurs at position $r\ge1$, each preceding pair sum
at positions $1,\ldots,r-1$ must be one. Consequently

```math
u+v\ge 3B/2-B/2^r,\qquad z\ge B/2^{r+1}.
```

The quantities on the right have integral half-sums, because $`r<m`$.
It follows that

```math
\lfloor(u+v+h)/2\rfloor+z\ge3B/4.
```

If there is no output one, every remaining pair sum is one, so
$u+v=3B/2-1$ and $z=0$. The same expression is at least $3B/4-1$.
These are all cases. $\square$

## 4. The exact inverse of the last ordinary pair

The main all-width step is an inverse calculation at four possible
extensions. For $m\ge4$ define

```math
T_{a,z}=((1+a)B/2-6,\ 3B/4-2+z),\qquad a,z\in\{0,1\}.
```

**Lemma 2.** The complete `01` predecessor set of each of the three
targets other than $T_{1,1}$ is

```math
\{(X,Y): X=4v,\ 0\le v<B/8,\quad
Y=3B/4-2-R_m(X)\}.\qquad\text{(4)}
```

For $T_{1,1}$ it is

```math
\{(X,Y): X=4v,\ 0\le v<B/4,\quad
Y=3B/4-1-R_m(X)\}.\qquad\text{(5)}
```

In particular, every bad-target predecessor has
$Y+R_m(X)=3B/4-2$, violating Lemma 1 whenever it follows a compulsory
overflow.

### 4.1 Inverting the second, overflowing step

Write its odd-low input as $(u,v)$, and put $r=R_m(u)$. Then
$r,v\ge B/2$. For target low word $w=(1+a)B/2-6$ and high word
$t=3B/4-2+z$, the ordinary sum $L=v+r$ obeys

```math
3B/2-5\le L\le3B/2-1.\qquad\text{(6)}
```

The low output bits, from outside inward, are

```math
b_0=0,\quad b_1=1,\quad b_2=0,\quad
b_3=\cdots=b_{m-2}=1,\quad b_{m-1}=a,
```

where the repeated interval can be empty. Also
$R_m(w)=3B/8-2+a$. The first pair sum is two, so $c_1=1$.
We now eliminate every carry pattern except

```math
c_2=0,\qquad c_3=c_4=\cdots=c_{m-1}=1.\qquad\text{(7)}
```

* If $c_2=1$, the output bit $b_2=0$ forces $c_3=1$.
  Therefore $Q\ge7B/16$ and (2) gives
  $`L\ge27B/16-2+a>3B/2-1`$, since $B\ge16$.
* If $`c_2=c_3=0`$, a carry cannot restart at a subsequent output-one
  position. A possible restart at the last bit requires $a=0,C=1$.
  Thus (2) gives $`L\le9B/8<3B/2-5`$.
* Otherwise $`c_2=0,c_3=1`$. If this carry stops before position $m-1$,
  let $r_0\le m-2$ be its last occupied position. Then
  $Q=3B/8-2^{m-1-r_0}$. Again a final restart requires $a=0,C=1$,
  so $a+2C\le2$. Equation (2) now gives
  $L\le3B/2-2-6+2=3B/2-6$, contradicting (6).

Thus (7) holds. Reading the digit equations gives pair sums
$2,0,2,\ldots,2$ until the last bit. Both $v$ and $r$ therefore have
the same first $m-1$ digits. For bits $e,f$,

```math
v=3B/4-2+e,\quad r=3B/4-2+f,\quad
u=(1+f)B/2-3.\qquad\text{(8)}
```

Substitution in (1) gives the complete possibilities:

| Target | Allowed $(e,f)$ | Second incoming carry |
| --- | --- | --- |
| $T_{0,0}$ | $(0,1),(1,0)$ | $0$ |
| $T_{0,1}$ | $(0,1),(1,0)$ | $1$ |
| $T_{1,0}$ | $(0,0)$ | $0$ or $1$ |
| $T_{1,1}$ | $(1,1)$ | $0$ or $1$ |

### 4.2 Inverting the first, nonoverflowing step

Its source has even $X$. Put $p=R_m(X)$ and $q=Y$, so $`p<B/2`$
and $q\ge B/2$. Its high equation gives
$p+q=3B/4-2+e-h_0$. On the other hand
$R_m(u)=3B/4-2+f$. Applying (2) to this step yields

```math
3Q+2C=e-f-h_0\in[-2,1].
```

The left side is a nonnegative integer. A nonzero $Q$ is at least one,
and a nonzero $C$ contributes two. Hence $Q=C=0$ and
$e=f+h_0$. This eliminates $(e,f)=(0,1)$, and all low-column additions
are carry-free. The first two source digit sums are one and zero, so
$X$ is divisible by four. The last source pair sum is $f$.

When $f=0$, the top bit of $X$ must also be zero, giving
$`0\le X<B/2`$ and (4). When $f=1$, that bit is unrestricted, giving
(5). Conversely, every state in (4) or (5) has exactly these carry-free
digit sums and an allowed choice $h_0=e-f$, so it is a predecessor.
This proves completeness, not only necessity. $\square$

## 5. A fixed finite calculation covers every schedule length

At width three, the even-low state space has sixteen elements:
$`X\in\{0,2,4,6\}`$ and $`Y\in\{4,5,6,7\}`$.
Compute the two exact relations $A$ and $D$ from (1), allowing both
incoming carries at both steps. Boolean relation multiplication gives

```math
A^4=A^3.\qquad\text{(9)}
```

The relation $DA^2$ has 42 edges, $DA^3$ has 44, and each has exactly
one vertex on any directed cycle:

```math
S_3=(2,5).\qquad\text{(10)}
```

Since (9) implies $A^k=A^3$ for every $k\ge3$, this is a calculation
for all $k\ge2$. It retains cycles of every length, not just fixed
points. Any infinite pulse-to-pulse path is eventually at $S_3$.
The accompanying certificate records both full relations, their powers,
and the two pulse graphs. The checker reconstructs edges directly with
bit reversal and uses transitive closure to determine cyclic vertices.

## 6. Induction forces every exterior prefix

For every $m\ge3$ put

```math
S_m=(2^m-6,\ 3\cdot2^{m-2}-1).\qquad\text{(11)}
```

Suppose the pulse prefix at width $m-1$ is eventually $S_{m-1}$.
Its four width-$`m`$ extensions are precisely $T_{a,z}$ in Lemma 2.
The two steps immediately preceding a pulse have schedule `01`, and
the step before those is a compulsory overflow from odd low digit.
Lemma 1 applies to the input of that last `01` pair. Lemma 2 excludes
all three bad extensions, leaving exactly $`T_{1,1}=S_m`$.

Together with (10), induction proves that for each fixed width $m$,
every sufficiently late pulse has exterior prefix $S_m$.
For a returning family, the same argument applies to every phase on
its recurrent local cycle, including cycles whose length is any multiple
of the overflow period.

## 7. The forced infinite words cannot return

View each exterior as a bit word read from its endpoint inward. Write
its low and high words as 2-adic integers $(x,z)$. The coherent prefix
limit of (11) is

```math
x=-6,\qquad z=-3.\qquad\text{(12)}
```

For the high word, $R_m(3\cdot2^{m-2}-1)=2^m-3$.
Both words in (12) are eventually ones. Low addition is ordinary
2-adic addition, $x'=x+z$. Define the real digit value of any radial
word $a$ by

```math
F(a)=\sum_{j\ge0}a_j2^{-j-1}.
```

For eventually-one input words, the pair sums are eventually two.
The incoming carry in every sufficiently deep high column is therefore
forced to one. Consequently the high output is uniquely determined,
is again eventually one, and obeys

```math
F(z')=\frac{F(x)+F(z)}{2^\delta}.\qquad\text{(13)}
```

There is no ambiguous critical carry tail. The eventually-one
representation, rather than the terminating representation of a dyadic
real, is used throughout.

The first two steps are exactly

```math
(-6,-3)\xrightarrow{1}(-9,-15)
\xrightarrow{1}(-24,-3).\qquad\text{(14)}
```

Indeed their low/high real values are initially $(3/8,3/4)$ and then
$(15/16,9/16)$, so their sums are $9/8$ and $3/2$.
For every integer $s\ge3$, an ordinary pair is

```math
(-3\cdot2^s,-3)\xrightarrow{0}
(-3(2^s+1),-3(2^s-1))\xrightarrow{1}
(-3\cdot2^{s+1},-3).\qquad\text{(15)}
```

The low/high real values before the pair are
$(3/2^{s+2},3/4)$; between its steps they are
$(3/4-3/2^{s+2},3/4+3/2^{s+2})$. Thus the first sum is less than
one and the second is $3/2$, proving both overflow labels and (15).
After `11(01)^k`, the low word is therefore

```math
-3\cdot2^{k+3}\equiv0\pmod4,
```

whereas the next pulse would require $-6\equiv2\pmod4$.
This is the contradiction.

For an actual, nonperiodic digit trajectory, the use of an infinite word
does not assume that a single finite numeral has every prefix (11).
Take later and later pulse-to-pulse segments. For every fixed width,
Section 6 fixes both endpoint prefixes once the segment is late enough.
There are finitely many choices of digits and carries at each width and
finitely many temporal phases in a segment. A diagonal subsequence
therefore gives a coherent infinite exterior segment with endpoints
(12). Every column equation survives the limit. Its evolution is unique
by the eventually-one carry argument, so (14)--(15) contradict its final
endpoint. This completes the theorem.

## 8. Investigation record and failed alternatives

The initial complete schedule probes found empty recurrent graphs for
`11(01)^k` at width $2k+1$ for $2\le k\le19$, with the last nonempty
pulse state exactly (11). The cases $k=0,1$ instead closed at widths
three and seven. These finite observations suggested the prefix
induction; they are not used to assert its unbounded scope.

A transfer experiment at widths four through sixteen started from all
four $T_{a,z}$, applied `11`, and iterated the full `01` reachable sets
until each set was unchanged. This closed the schedule-length parameter
separately at each tested width, but did not close the width parameter.
At widths five through sixteen the good candidate first returned when
$k=\lceil m/2\rceil$. That apparent escape to larger widths is why a
finite period sweep alone is insufficient. The inverse lemma supplies
the missing all-width step. Its complete predecessor formula was first
checked at widths four through twelve before being derived in Section 4.

Two scalar ranking proposals failed and are retained as counterexamples:

* The aggregate radial discrepancy $E=D-K$ decreases even with only one
  extra overflow. For schedule `(1,1,0,1,0,1)`, a reachable carry-mask
  edge goes from $(c,d,k)=(42,1,0)$ to $(10,37,42)$, with $E:1\to0$.
  For schedule `(1,1,0,1)`, the edge $(11,0,0)\to(10,5,11)$ has
  $E:0\to-1$. Thus a proposed nondecreasing rank is invalid.
* With $q=2k+2$, the weights
  $\alpha_t=2^{k-\lfloor t/2\rfloor+1}$ and
  $`\beta_t=(\alpha_t-\alpha_{t-1})/2`$ (cyclic subscripts) suggest
  $`P=\sum_t\alpha_tc_t+\beta_t(d_t-\delta_tk_t)`$.
  Reachable increments have minimum $-4$ and maximum $2$ for $q=6$,
  and minimum $-8$ and maximum $18$ for $q=8$. This is also not a
  monotone rank.

Those counterexamples came from exact-period radial graphs. They refute
the proposed ranks but do not substitute for the all-multiples argument
in Sections 5--7. The earlier
[real aggregate counterexample](binary-periodic-overflow-schedules.md#5-the-analytic-route-investigated-before-the-schedule-proof)
remains another reason to retain digit-level carry compatibility.

## 9. Reproduction and proof boundaries

```bash
python3 scripts/certify_binary_single_extra_overflow.py
python3 -m unittest tests.test_binary_single_extra_overflow
```

The script saves the finite seed certificate, independently validates it,
checks the two small base exclusions with the existing independent
schedule validator, and exhaustively cross-checks Lemmas 1--2 at bounded
widths. Its rational checks of (14)--(15) are regression checks of the
formulas; the all-width and all-$`k`$ justification is the derivation above.
No claim about base ten, multiple optional overflows per primitive
schedule, or an unrestricted binary minimum-growth theorem follows here.
