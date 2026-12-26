# Repeating carry cycles in the width-fifteen catalogue

**English** · [简体中文](width15-carry-pumping.zh-CN.md) · [Topic index](topics.md)

This investigation extends the controlled insertion experiment to the
180 retained accepting paths in the frozen width-fifteen classification.
The graph obtained by forgetting digit coordinates has 73 vertices,
132 edges, and 1,024 simple directed cycles. Its large number of cycles
does not imply a large number of feasible arithmetic continuations.

Of 245,322 controlled insertion templates, 245,307 now have an
all-repetition conclusion: they either retain the original base or
permit no positive insertion. The remaining 15 templates reduce to
nine distinct state/suffix forms. They are explicitly unresolved beyond
32 repetitions. No new accepting base was found in this experiment.

The scope is one chosen simple cycle repeated at one position of a fixed
accepted path, with the original accepting suffix retained. Arbitrary
mixtures or nested excursions are not covered. The enlarged graph has
branching strongly connected components, so the older argument that
every closed excursion is a power of its component's single simple
cycle does not transfer to this catalogue.

## 1. What is enumerated, and what is proved

Bits are ordered `(c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R)`, as in the
[parametric classification](parametric-core-base-classification.md).
For each retained accepting path, select an insertion vertex and a
simple cycle containing it. Rotate the cycle to that vertex, repeat
its complete traversal $n$ times, and retain the original suffix.
An even accepting edge stays in the suffix. Identical
prefix/cycle/suffix/parity templates are merged.

There are 152,094 distinct prefix/cycle pairs. Shared-prefix caching
reduces their evaluation to 2,496 distinct exact fixed-carry edge
queries. This is an implementation economy, not a relaxation of digit
bounds, integrality, or center conditions.

| Final conclusion | Templates | Reason valid for every repetition count |
| --- | ---: | --- |
| Only the original base | 369 | A complete numeric state returns after one loop; fixed-carry-path base rigidity applies to every repetition. |
| No positive insertion accepts | 244,900 | A repeated prefix first becomes impossible by repetition four; every earlier positive repetition is checked exactly. |
| Only zero insertions, in base two | 38 | A quadratic invariant or finite divisor identity restricts the base to two; its prefix fails within two inserted loops. |
| Still unresolved | 15 | The first 32 repetitions are checked, with no positive acceptance. |

For the failed-prefix row, first failure occurs at repetition one in
244,578 templates, two in 286, three in 13, and four in 23. A failure
at $k$ excludes all $n\ge k$ because every such word contains the same
invalid prefix. This is stronger than a finite search with no matches.

An intermediate version stopped as soon as a prefix domain became
finite. Forty-three cases reached a singleton base, either 2 or 26;
that base need not equal the source path's accepted base. Continuing
those exact domains makes every such prefix fail shortly afterward.
They are included in the 244,900 failures, not left as finite-base
possibilities. The initial 32-repetition classification also left 53
self-loop templates unresolved; the norm argument below resolves 38.

## 2. The new shortest paths

The two shortest new paths have the following odd-center expressions:

| Base | Width | Center expression |
| ---: | ---: | --- |
| 27026 | 13 | `(27026-b)/16384` |
| 51326 | 15 | `(51326-b)/65536` |

A fixed carry sequence still determines at most one base. Inserting a
loop changes the sequence, so that rigidity theorem alone cannot
exclude a different base. Exact digit inequalities and integrality are
retained while the base remains a variable.

The shortest paths are:

```text
27026:
10001110, 00001100, 01001001, 11010010,
10110001, 00110111, 00111111

51326:
10011110, 01101001, 10010011, 01100011,
11000010, 11000001, 11010011, 11110011
```

At the base-27026 path there are 1,075 possible simple-cycle insertions
in this catalogue. Of these, 1,069 fail on their first traversal. Five
of the six survivors fail by their second or third traversal, and none
accepts at a positive repetition before failing. Only the `00001100`
self-loop at depth one remains unresolved.

At the base-51326 path there are 3,237 insertions. Of these, 3,228 fail
on their first traversal. Eight of the nine survivors fail by their
second or third traversal, without an intervening positive acceptance.
Only the final `11110011` self-loop remains unresolved. The report
retains each surviving loop word and its exact failure cutoff.

For an explicit failed repetition, at depth three of the 27026 path
insert the loop
`11100000,10010001,01100011,11010010`. Its third traversal requires

```math
f_L=\frac{-2770979b+3331318}{33554432}\ge0,
```

which forces $b\le1$, whereas the accumulated progression already
requires $b\ge37624722$. Every third or later repetition is therefore
impossible. At depth three of the 51326 path, the rotated same cycle
`11010010,11100000,10010001,01100011` fails on its second traversal:

```math
f_L=\frac{-28355b-355334}{524288}<0
```

for every positive base. Such digit contradictions, with their full
incoming domains and intermediate states, underlie the failure counts.

## 3. A uniform norm test for a fixed carry self-loop

Every fixed inward carry edge has the coordinate form

```math
v'=Av+\delta(b),\qquad
A=\frac14\begin{pmatrix}-3&-2\\2&-4\end{pmatrix},\qquad
v=\binom pt.
```

For a self-loop, the translation is constant along the repetition.
Its fixed point $f(b)=(I-A)^{-1}\delta(b)$ exists, with

```math
(I-A)^{-1}=\frac1{15}\begin{pmatrix}8&-2\\2&7\end{pmatrix}.
```

The centered coordinates $z=v-f(b)$ obey $z'=Az$. The positive
definite quadratic form

```math
Q(u,v)=4u^2-2uv+4v^2
```

is invariant because $`A^T\begin{pmatrix}4&-1\\-1&4\end{pmatrix}A`$
equals the same matrix. The initial symbolic state supplies an exact
quadratic polynomial $Q_0(b)$.

Independently substitute free $p,t,b$ through the fixed suffix. Its
necessary center equality has the form

```math
\alpha p+\beta t+\gamma b+\eta=0.
```

After centering it becomes
$\alpha u+\beta v+\ell(b)=0$. Cauchy--Schwarz in the quadratic form
gives the necessary inequality

```math
\ell(b)^2\le
\frac{4\alpha^2+2\alpha\beta+4\beta^2}{15}\,Q_0(b). \qquad\text{(1)}
```

This drops all other digit and carry restrictions, so it can safely
exclude bases but cannot certify an acceptance. The 25 distinct
state/suffix forms reduce to the following polynomial tests after
clearing a positive common factor. The certificate IDs identify every
individual form in the artifact.

| Certificate IDs | Necessary polynomial $P(b)\le0$ | Consequence used |
| --- | --- | --- |
| 0, 1 | $-8b^2-29b-38$ | Norm alone is uninformative; divisor identity below gives $b\le9$. |
| 2, 3 | $119b^2-328b+59$ | $b\le2$ |
| 4, 5 | $15311b^2-36382b+11471$ | $b\le2$ |
| 6, 10, 11 | $-208b^2+56b+551$ | No finite upper bound |
| 7, 8, 12, 13 | $-56896b^2-395248b+408119$ | No finite upper bound |
| 9, 16 | $373079b^2-1114798b+127319$ | $b\le2$ |
| 14, 15, 18, 19 | $337856b^2-1520272b-1109809$ | $b\le5$ |
| 17 | $-3570064b^2-19665832b-11951329$ | No finite upper bound |
| 20, 21 | $726464b^2-694768b-3621721$ | $b\le2$ |
| 22, 23 | $4067264b^2-6937168b-4500121$ | $b\le2$ |
| 24 | $-6137b^2-222761b-2040302$ | No finite upper bound |

Each positive-leading-coefficient bound is checked by positivity of
$P$ and $P'$ at the first excluded integer. The symbolic base
progression in each bounded case leaves only $b=2$. The original
suffix accepts only before an insertion, and base two disappears from
the repeated prefix domain within two insertions. This proves the
38 all-repetition exclusions, including padded copies of the same form.

### 3.1. The finite divisor identity and its second orientation

For certificate 0, the loop is `00001100` and the suffix is one
even-center edge with those same bits. With $c=b-1$, the fixed point
is $(2c/15,8c/15)$ and the center line is $7u+2v=0$.
For certificate 1, the loop is `11000000` with an immediate odd
center. Its fixed point is $(8c/15,2c/15)$ and its center line is
$-u+4v=0$.

Both initial norms equal

```math
Q_0=\frac{8c^2+45c+75}{120}.
```

In the first orientation $Q=60u^2$; in the second $Q=60v^2$.
Set respectively $K=15p-2c$ or $K=15t-2c$, both integers. Then

```math
32K^2=8c^2+45c+75,
\qquad (32K)^2-(16c+45)^2=375. \qquad\text{(2)}
```

The two positive factors $`|32K|-(16c+45)`$ and
$`|32K|+(16c+45)`$ have product 375, so their difference is at most
374. Hence $16b+29\le187$, or $b\le9$. Their respective initial
progressions $b\equiv2\pmod{16}$ and $b\equiv2\pmod{32}$ leave
only base two. This extends the earlier divisor argument to the
second carry orientation; it is not a new claim about arbitrary loops.

## 4. An exact two-target recurrence for the base-51326 loop

After the shortest prefix, the coordinates at `11110011` are

```math
p_0=\frac{64361b+80466}{65536},\qquad
t_0=\frac{16237b+8282}{32768}.
```

Repeating that self-loop gives

```math
p'=\frac{-3p-2t+7b-7}{4},\qquad
t'=\frac{p-2t+b-1}{2}, \qquad\text{(3)}
```

and the retained odd center requires $4t-p-b+1=0$. Its fixed point
is $(13(b-1)/15,7(b-1)/15)$, which lies on the center line.
Consequently the center residual is homogeneous after centering.
Write the residual after $n$ insertions as

```math
\frac{C_n b+D_n}{65536\,4^n}.
```

The numerator sequences satisfy, for every $n\ge0$,

```math
X_{n+2}=-7X_{n+1}-16X_n,\qquad
(C_0,D_0)=(-1,51326),\quad
(C_1,D_1)=(56727,849838). \qquad\text{(4)}
```

This follows from the characteristic polynomial of $4A$; the
independent checker also verifies the corresponding operator identity
before using any sample terms. The following reductions apply to
every repetition count.

1. The recurrence gives $C_n\equiv7\pmod8$, so $C_n$ is nonzero
   and odd. An integer base requires $`C_n\mid D_n`$.
2. The Wronskian satisfies

   $$C_nD_{n+1}-C_{n+1}D_n =-16^n\cdot 2^{19}\cdot5\cdot11\cdot101.$$

   Therefore any integer-base center must have $C_n\mid5555$.
3. The recurrence also preserves the scaled norm

   $$C_{n+1}^2+7C_nC_{n+1}+16C_n^2 =16^n\cdot 2^{19}\cdot6137. \qquad\text{(5)}$$

   Modulo 101, the initial norm is 72 and $72^{50}\equiv-1$.
   If $101\mid C_n$, the left side would be a square, while the
   right side is a nonsquare because $16^n$ is a nonzero square.
   Thus 101 never divides $C_n$.
4. Among the signed divisors of 55, only $-1$ and 55 are congruent
   to seven modulo eight.

Hence the all-index necessary condition is

```math
\boxed{C_n=-1\quad\text{or}\quad C_n=55.} \qquad\text{(6)}
```

Equation (6) is a reduction, not a solution of the two recurrence
equations. Neither (1) nor (5) bounds the repetition count. The first
33 exact terms, $0\le n\le32$, have an integral center base only at
$n=0$. A future solution of (6) would still have to satisfy
$`C_n\mid D_n`$, positive even base bounds, and every carry/digit
restriction along the entire prefix and suffix.

## 5. An exact two-target recurrence for the base-27026 loop

The unresolved insertion point is `00001100`, with

```math
p_0=(b-2)/16,\qquad t_0=(5b-2)/8.
```

Its self-loop is

```math
p'=\frac{-3p-2t+2b-2}{4},\qquad
t'=\frac{p-2t+2b-2}{2}, \qquad\text{(7)}
```

and the retained five-edge suffix requires

```math
\frac{1451p+3346t-2182b+2707}{1024}=0. \qquad\text{(8)}
```

Writing the residual after $n$ insertions as
$`(C_n b+D_n)/(16384\,4^n)`$ gives

```math
X_{n+3}=-3X_{n+2}+12X_{n+1}+64X_n, \qquad\text{(9)}
```

with initial pairs

```math
(-1,27026),\quad(-39593,-26862),\quad(81327,455458).
```

The characteristic polynomial is
$(x-4)(x^2+7x+16)$. Unlike the preceding loop, the retained center
line does not pass through the fixed point, so the additional root
four is essential. Dropping it would give an incorrect recurrence.

### 5.1. Deriving a conic identity for the two numerator sequences

Center (7) at $f=(2(b-1)/15,8(b-1)/15)$. The two initial coefficient
columns, ordered by $b$ and the constant term, form the matrix

```math
T=\begin{pmatrix}-17/240&1/120\\11/120&17/60\end{pmatrix},
\qquad T^{-1}=\begin{pmatrix}-68/5&2/5\\22/5&17/5\end{pmatrix}.
```

Let $L=(1451/1024,1673/512)$. In centered coordinates (8) becomes

```math
Lz-\frac{51}{256}b+\frac{729}{1024}=0.
```

Set $E=4^n$ and $`r=16384E\,LA^n`$. Then

```math
U=C_n+3264E,\qquad V=D_n-11664E,\qquad
r=(U,V)T^{-1}.
```

The dual form has matrix
$`Q^{-1}=\frac1{15}\begin{pmatrix}4&1\\1&4\end{pmatrix}`$.
Since $AQ^{-1}A^T=Q^{-1}$ and $LQ^{-1}L^T=4$,

```math
rQ^{-1}r^T=4\cdot16384^2 E^2.
```

Substitution and expansion give the exact identity

```math
\boxed{
38C_n^2-29C_nD_n+8D_n^2+586320C_nE-281280D_nE
 +1758438400E^2=0.} \qquad\text{(10)}
```

The validator reconstructs $T^{-1}$, checks the dual norm identity,
and expands all six coefficients; it does not infer (10) from a
finite list of successful terms.

### 5.2. Divisibility and a complete modular orbit

Again $C_n\equiv7\pmod8$, by (9) and its three initial values.
Thus an integral center base requires a nonzero odd $`C_n\mid D_n`$.
Reducing (10) modulo $C_n$, and using $\gcd(C_n,E)=1$, gives

```math
C_n\mid25\cdot149\cdot461,
```

because $1758438400=2^{10}\cdot5^2\cdot149\cdot461$.

To remove 149, work with the normalized dual row
$r/E=16384LA^n$ modulo 149. It starts at $(23216,53536)$ modulo
149 and advances by right multiplication by $A$. It returns to its
starting row after exactly 25 displayed transitions. Throughout this
closed period,

```math
C_n/E=(r/E)\binom{-17/240}{11/120}-3264\ne0\pmod{149}.
```

All denominators are units modulo 149. The artifact saves every row
and nonzero residue, and the validator checks the closing equality.
This is a finite-period proof covering all indices, not a 25-step
sample. Hence $149\nmid C_n$.

If $25\mid C_n$, then $25\mid D_n$. In (10), the quadratic terms
would be divisible by 625, the two linear-in-$`E`$ terms by 125, but
the last term has 5-adic valuation exactly two. This is impossible.
Therefore an integer center base requires $C_n\mid5\cdot461=2305$.
Among its signed divisors, the only ones congruent to seven modulo
eight are $-1$ and $-2305$. Thus

```math
\boxed{C_n=-1\quad\text{or}\quad C_n=-2305.} \qquad\text{(11)}
```

As with (6), these target equations remain unresolved in general.
The exact terms through $n=32$ have an integral center base only at
$n=0$. A target value alone would still not certify an accepted core.

## 6. What failed, and what remains open

The much larger catalogue does not immediately provide a repeatable
different-base construction. Most apparent loops cannot be traversed
even once from the specified symbolic prefix. Short feasible loops
can fail on their next traversal. Repeating a complete numeric-state
loop generates widths within its original base by rigidity.

The norm method resolves additional self-loops but is not universal:
the polynomials for the 27026 and 51326 suffixes are negative for every
positive base, so their necessary inequalities offer no upper bound.
Promoting that failure of a proof method to either existence or
nonexistence would be unjustified. The exact recurrence reductions
(6) and (11) provide a narrower arithmetic problem instead.

The 15 remaining templates consist of six based on saved base-two
paths, six based on base-1106 paths, two padded versions of the
base-27026 insertion, and one base-51326 insertion. Their nine
distinct state/suffix forms and all initial states are saved. No claim
is made that these cases fail after the 32-repetition budget, that the
catalogue covers all larger-width carries, or that a repeating
different-base construction is impossible.

This work proves no additional Lychrel number or new base family. It
organizes a large controlled search into short exact exclusions,
quadratic bounds, and explicitly stated Diophantine targets. No
mathematical novelty claim is made.

## 7. Reproducibility and independent checks

```bash
python3 scripts/probe_width15_carry_pumping.py
python3 scripts/validate_width15_carry_pumping.py
```

The summary is `results/width15_carry_pumping.json`. Its compressed audit
retains every template outcome and every distinct symbolic edge query.
The producer never modifies the frozen width-fifteen classification or
any earlier pumping report.

The validator imports none of the production affine/domain or pumping
routines. Its separate Fraction implementation recomputes all 2,496
edge domains, independently enumerates all 1,024 simple cycles, rebuilds
the full template inventory, and replays every one of the 245,322
outcomes. It checks all 25 norm certificates, both all-index recurrence
reductions, and the original integer return maps for the two focused
new-base controls. The validation record binds the report, compressed
audit, documents, scripts, and independent arithmetic helpers by SHA-256.
