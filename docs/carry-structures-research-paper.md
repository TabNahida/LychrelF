# Carry Structures in Retained-Width Reverse-and-Add Systems

## Abstract

This paper assembles two complementary investigations of auxiliary
reverse-and-add dynamics. For an odd-base map, stationary exterior words
reduce temporal entry questions to complete inverse carry relations. Under
a single-critical-site, valuation-two hypothesis, we prove an all-width
bound on the number of stationary blocks that any iterate can acquire.
The proof combines unrestricted predecessor obstructions, a reflected
short-center column, parity, and strong induction on initial width. A
separate exhaustive certificate in base 3507 proves a sharp conditional
four-step entry bound and supplies an actual retained-width witness. For
a different map in base 122, we derive an exact normalized carry equation,
classify the first exterior interface for every temporal period, and
exclude a specified class of additive conservation laws by an exact rank
witness. These results constrain possible self-similar constructions;
they do not establish a new ordinary Lychrel number or unrestricted
survival of a finite auxiliary seed. Mathematical deductions, complete
finite certificates, and exploratory observations are identified separately.

## 1. Motivation and the distinction between dynamics

For an integer base $b\ge2$, ordinary reverse-and-add is

$$
T_b(n)=n+\operatorname{reverse}_b(n),
$$

where the digits of $n$ are its canonical base-$b$ representation.
Zeros at the beginning of the reversed string have no numerical value.
A Lychrel seed never reaches a palindrome under iteration. This repository
counts an initially palindromic seed as success at time zero. A long
palindrome-free computation remains finite evidence unless a proof
controls every subsequent step.

One possible proof strategy is to identify an exterior pattern that
reproduces while the interior follows a simpler recurrence. Carries make
this difficult: an apparently stable exterior can fail when its finite
center closes. The present program therefore treats exterior relations
as necessary conditions and checks central compatibility separately.
It studies other bases to expose exact arithmetic mechanisms before
attempting any transfer to ordinary dynamics.

A **retained word** is a pair $(c,n)$, with $0\le c<b^n$, whose width
$n$ includes leading zeros. Width zero is allowed. Let $R_n(c)$ reverse
exactly these $n$ digits. The odd-base auxiliary map is

$$
v=c+R_n(c),\qquad
Q_b(c,n)=(v+R_n(v)+1,n+1),\qquad v<b^n.                 \tag{1}
$$

The inequality is the domain condition. Each defined map increases
retained width by one. Neither this condition nor retained reversal may
be replaced by canonical integer reversal.

The second auxiliary map uses base 122. With $M=122^n$, define

$$
h=c+R_n(c)+1-M,\qquad
\widehat F(c,n)=(113M-1-h-R_n(h),n+1),\quad 0\le h<M.     \tag{2}
$$

The narrower map $F$ additionally requires $h+R_n(h)\ge M$.
All base-122 statements below concern the broad map $\widehat F$
unless explicitly qualified. Equations (1), (2), and $T_b$ describe
different systems. Their relationships require exact embeddings; the
results here supply no general transport of auxiliary behavior to an
ordinary Lychrel seed.

For low-first digits $d_0,\ldots,d_{n-1}$, the radial symbols are
$x_j=d_j+d_{n-1-j}$, read from the exterior inward. They lie in
$0,\ldots,2b-2$. A radial word $S$ of length $L$ specifies $2L$
outside digits through their sums, without prescribing their individual
splits. We write $S[C]$ for this exterior with literal retained center
$C$. Its **$S$-depth** is the number of consecutive copies of $S$
at the exterior.

## 2. Necessary carry paths and imported structural lemmas

### 2.1 Complete raw columns

For $Q_b$, a carry row is $(a,d,e,f,p)$: four Boolean carries and a
pending output digit $0\le p<b$. A radial input $x$ and inward bits
$(A,D,E,F)$ give

$$
\begin{aligned}
u&=x+a-bA,&v&=x+D-bd,\\
\mathrm{low}&=u+v+e-bE,&p'&=u+v+F-bf.
\end{aligned}                                                    \tag{3}
$$

All four intermediate values must be digits. The output is
$y=\mathrm{low}+p$, and the next row is $(A,D,E,F,p')$.
The two exterior roots are $(0,0,1,0,0)$ and $(0,0,1,1,1)$.
The relation $X\to Y$, or $X\in\operatorname{Pre}(Y)$, means a
complete necessary length-$L$ path with either root and unrestricted
terminal carries. Every actual map whose source has at least $2L$
digits supplies such an edge. A necessary edge need not admit a finite
center. Powers of $\operatorname{Pre}$ retain this distinction.

### 2.2 Stationary positivity

The [stationary-ray theorem](auxiliary-stationary-rays.md) proves that,
for every odd $b\ge3$, a necessary stationary ray exists precisely when

$$
5\notin\{\pm2^j\pmod {2b+7}:j\ge0\}.                    \tag{4}
$$

Call such a base **stationary-positive**. The proof conjugates ordinary
stationary carry transitions to multiplication by $-2$ modulo $2b+7$
and identifies the forbidden trap coordinates. It also checks that
represented modular successors satisfy all digit inequalities, so (4)
is a sufficiency statement as well as an obstruction.

Write $b=2m+1$. The root cycle starts at $A(k=1)$; its reference states
have form $(c,d,1-c,1-d,k)$, with classes $A,B,C,D$ corresponding to
$(c,d)=(0,0),(0,1),(1,0),(1,1)$. A **critical site** is $A(k=m)$ or
$D(k=m)$, equivalently a reference second sum at the carry boundary
$b-1$. There are at most two on a positive root cycle. Let $S$ be
the emitted word and $L$ its length. With $r=k+d-c$,

$$
S_j=r_j+r_{j+1},\qquad r_0=r_L=1.                       \tag{5}
$$

The same theorem proves an exact padding identity: while an outside
$S$ block persists, its literal residual center evolves by actual
$Q_b$. An inner first-addition overflow changes the last outside pair.
Thus persistent padding permits stripping an actual orbit, not merely
stripping a necessary prefix path.

### 2.3 Interval classification and parity

The [interval theorem](odd-interval-pulses.md) applies to every
stationary-positive odd $b>5$. Put $\nu=v_2(b+5)$, and let $q\le2$
be the number of critical sites. In every complete chain
$W_2\to W_1\to S$, the intermediate $W_1$ belongs to exactly
$(\nu+1)^q$ classified interval words. At a critical phase $i$, choose
$\ell\in\{0,\ldots,\nu\}$, and set

$$
h_j=\sigma(-1)^{i-j}\quad(i-\ell+1\le j\le i),\qquad
P_j=S_j+m(h_j+h_{j+1}),                                \tag{6}
$$

with height zero elsewhere, $\sigma=-1$ at $A$ and $+1$ at $D$.
Distinct supports do not overlap and $h_0=h_L=0$.

Two consequences from the [finite-center theorem](odd-interval-centers.md)
are essential. First,

$$
\sum_jP_j=\sum_jS_j+2m\sum_{j=1}^{L-1}h_j
$$

is even by (5). Any full width-$2L$ realization of $P$ is therefore
an even integer, since the base is odd. Every actual $Q_b$ output is
odd, because retained reversal preserves parity and (1) adds one.

Second, on **every** complete necessary path into an interval word,

$$
a_L+d_L\equiv m\sum\ell\pmod2.                         \tag{7}
$$

This identity includes allowed first-carry switches; it is not restricted
to a preferred constructive path. An empty actual center requires
$a_L=d_L$ and $e_L=f_L$. The same theorem constructs actual two-map
realizations of every interval word, with exact minimum initial width
$2L+(m\sum\ell\bmod2)$. These are finite realizations, rather than
infinite survival results.

## 3. An all-width bound at one valuation-two critical site

**Theorem 1.** Suppose $b=2m+1\ge51$ is stationary-positive, its root
cycle has exactly one critical site, and $v_2(b+5)=2$. For any initial
retained width $n$ and any defined iterate,

$$
S\text{-depth}\ge d\ge1
\quad\Longrightarrow\quad
n\ge2L+(2L-3)(d-1).                                    \tag{8}
$$

No source narrower than $2L$ ever acquires $S$. From width at least
$2L$, first entry, if it occurs, takes at most three maps. Once lost,
$S$ cannot be recovered.

The following proof presents the full boundary and induction argument
from [the all-width growth theorem](odd-single-critical-growth.md).
The hypothesis implies $m\equiv3\pmod4$, so $m$ is odd. The interval
family consists of $S,P_1,P_2$.

### 3.1 The local obstruction and its stronger consequence

The imported [single-critical depth theorem](odd-single-critical-depth.md)
establishes the unrestricted necessary-language statements

$$
\operatorname{Pre}^2(P_2)=\varnothing,\qquad
\operatorname{Pre}^3(P_1)=\varnothing.                  \tag{9}
$$

Its proof resets arbitrary inverse carry stacks before the unique
critical site and checks exact affine integer domains for all parameters
$m=64t+r\ge25$, $r=3,7,\ldots,63$. The local layer counts are
$8,16,20,20,16,28,24,0$ and $16,64,24,56,64,32,32,0$, respectively.
The critical-$D$ case follows by the proved complement transformation.
These parameter calculations have no base cutoff.

Combining (9) with interval classification gives the stronger assertion

$$
W_4\to W_3\to W_2\to W_1\to S\quad\Longrightarrow\quad W_1=S. \tag{10}
$$

Indeed $W_1=P_1$ supplies three forbidden predecessor edges; $W_1=P_2$
supplies two by taking a suffix. No assumption that earlier words avoid
$S$ is needed. Consequently an actual first entry from width at least
$2L$ cannot take four or more maps.

Suppose a necessary path leaves $S$ and returns. At its first return,
the final nonstationary word is $P_1$ or $P_2$. There is a path from
$S$ to that word. Prepend enough valid stationary self-edges $S\to S$,
then take a suffix of length three or two, contradicting (9). This proves
no recovery. Actual widths after an $S$ occurrence always supply all
$L$ pairs, so the argument applies to actual trajectories. Mere
emptiness of an *avoiding* language would not justify these self-edges;
the unrestricted form of (9) is indispensable.

### 3.2 Reflection and the short boundary

A width-$(2L-1)$ source has $L-1$ pairs and one middle digit $z$.
After the actual outside columns, write its row as $(a,d,e,f,p)$.
The middle equations are

$$
u=2z+a-bd,\qquad \mathrm{low}=2u+e-bf,
\qquad 0\le z,u,\mathrm{low},p<b.                       \tag{11}
$$

Its final output pair is $\mathrm{low}+p$. Replace $z$ by the
synthetic pair sum $x=2z$, and use target row

$$
(A,D,E,F,p')=(d,a,f,e,\mathrm{low}).                     \tag{12}
$$

In (3), both first digits then equal $u$ and both second digits equal
$\mathrm{low}$. This is a legal necessary column. Thus the actual
first image $Y$, of full width $2L$, has a necessary predecessor
$X^*\to Y$. Both carry pairs were reflected. No finite realization
of the synthetic word $X^*$ is asserted.

If $Y\to S$ is also necessary, classification makes $Y$ an interval
word. Its full-width integer is even, whereas an actual $Q_b$ output
is odd. We have proved the universal short-boundary lemma

$$
\text{no actual width-}(2L-1)\text{ source maps into }\operatorname{Pre}(S).
                                                               \tag{13}
$$

This part needs only stationary positivity and odd $b>5$.

### 3.3 All four possible short-source entry horizons

Suppose a width-$(2L-1)$ source eventually acquires $S$. Its first
image $Y$ has width $2L$; the three-map conditional entry bound
leaves exactly times $1,2,3,4$ from the short source.

At times one or two, $Y\in\operatorname{Pre}(S)$; at time one use
the self-edge $S\to S$. Equation (13) excludes both. At time four,
reflection supplies four necessary edges ending in $S$. Equation (10)
forces the preceding actual word already to contain $S$, contradicting
first entry.

For time three, write $X^*\to Y\to Z\to S$. Classification gives
$Z=P_1$ or $P_2$, since $Z\ne S$. If $Z=P_2$, the first two
edges contradict $\operatorname{Pre}^2(P_2)=\varnothing$. If $Z=P_1$,
the actual source $Y$ has exactly $2L$ digits. Equation (7) forces
$a_L+d_L\equiv m\equiv1\pmod2$, but its empty center requires
$a_L=d_L$. This contradiction excludes the remaining case.

Every smaller source that eventually reaches $S$ must cross width
$2L-1$, because width increases by one and $L$ pairs require $2L$
digits. Hence no width below $2L$ succeeds. The threshold $2L$ is
attained at time zero: split each $s\in S$ into legal digits
$\min(s,b-1)$ and $s-\min(s,b-1)$.

### 3.4 Strong induction and growth returns

Choose an iterate of depth $d\ge1$, starting at width $n$. We know
$n\ge2L$. Let its first $S$ occurrence be at time $j\le3$, allowing
$j=0$. No recovery implies $S$ persists to the chosen iterate.
Strip that block at first entry. The padding identity gives an actual
residual trajectory starting at width

$$
n'=n+j-2L\le n-(2L-3)<n.                               \tag{14}
$$

Here $L\ge2$: a length-one root cycle would require $2b+7\mid15$,
impossible for $b\ge51$. For $d\ge2$, strong induction on initial
width applies to the residual depth $d-1$, giving
$n'\ge2L+(2L-3)(d-2)$. Combined with (14), this proves (8). For $d=1$,
the boundary theorem suffices. Empty centers and time zero are included;
no general small-center lifetime estimate is assumed.

Equivalently, depth is bounded by

$$
B(n)=\max\left(0,1+\left\lfloor\frac{n-2L}{2L-3}\right\rfloor\right).
$$

A compatible positive $q$-block return has form
$Q_b^{2Lq}(C)=S^q[C']$, with unchanged residual width. A finite cycle
of such returns, including different positive block counts, could be
repeated by the padding identity and accumulate unbounded depth from one
fixed initial width. Equation (8) excludes this architecture.

The [late-center construction](odd-late-center-words.md) attains first
entry at time three, at every width $n\ge2L+1$, in the infinite
subfamily $b=3\cdot2^k-1$, $k=360j+9$. Neither time-three attainment
at width $2L$ in every eligible base nor optimality of the depth
coefficient is asserted.

## 4. A certified fourth entry in base 3507

Higher valuation changes the obstruction depth. In base $3507$,
$m=1753$, $\nu=3$, the stationary word has $L=696$, and its sole
critical site is $A$ at phase 681. The interval family is
$S,P_1,P_2,P_3$. The [complete finite certificate](../results/odd_higher_valuation_entries_certificate.json.gz)
and [derivation](odd-higher-valuation-entries.md) establish:

| Target | Inverse depth | First empty phase | Largest layer | State occurrences |
|---|---:|---:|---:|---:|
| $P_2$ | 2 | 686 | 48 | 10,756 |
| $P_3$ | 3 | 684 | 816 | 51,472 |
| $P_1$ | 4 | 692 | 10,368 | 290,448 |

Every product becomes empty before phase 696. A five-map first-entry
chain ending in $S$ has penultimate word $P_1,P_2$, or $P_3$.
Its preceding suffix contradicts the corresponding row of the table.
Thus, **for initial width $n\ge1392$, if $S$ is reached, first entry
occurs within four maps**.

This is an exhaustive finite-base theorem. Each depth-$d$ calculation
starts with all $2^d$ root stacks and retains every legal successor
stack, without central filtering. Lossless row and stack interning saves
every complete layer. An independent checker reconstructs columns using
sum/difference equations rather than producer inversion, tries all
sixteen inward bit choices, and compares entire sets. It compares 2065
layers, 352,676 state occurrences, and 2062 spatial stack columns.

The bound is attained by an actual width-1393 source. Its four terminal
rows, ordered from source toward $S$, are

$$
(0,0,0,0,826),\ (0,0,1,1,871),\ (1,0,0,0,1),\ (0,0,1,0,0).
$$

They close the following literal centers, written low-first:

| Time | Center | Total width |
|---:|---|---:|
| 0 | [232] | 1393 |
| 1 | [928,826] | 1394 |
| 2 | [2,2,871] | 1395 |
| 3 | [1747,8,1747,1] | 1396 |
| 4 | [3497,3,4,3497,0] | 1397 |

For example, the first row sends $232\to464\to928$, then appends
826. The second first addition gives $[1754,1754]$; its second addition
with incoming one gives $[2,2]$ and outgoing one, before appending 871.

The certificate supplies the entire source prefix
$x_0,\ldots,x_{695}$. Set $l_j=\min(x_j,3506)$, $h_j=x_j-l_j$.
The literal source is
$[l_0,\ldots,l_{695},232,h_{695},\ldots,h_0]$.
Its most significant retained digit is **zero**. This is an actual
retained-width witness, not a canonical-width ordinary reverse-and-add
orbit. Full digit replay verifies 11,156 addition columns and the
entry flags $[\mathrm{false},\mathrm{false},\mathrm{false},\mathrm{false},\mathrm{true}]$.
The theorem supplies no shorter-width classification, uniform
valuation-three bound, or automatic entry claim.

## 5. Exact carry normalization in base 122

For (2), rows are $q=(a,d,e,f,k)$, with four bits and $0\le k\le121$.
Use (3) with $b=122$, replacing $p$ by $k$ and $p'$ by
$\mathrm{high}$. The output is now complemented:

$$
y=242-\mathrm{low}-k,\qquad q'=(A,D,E,F,\mathrm{high}).  \tag{15}
$$

The exterior roots are $(1,1,0,f,9+f)$, $f=0,1$. The complete raw
relation has 1952 rows and 474,336 legal columns, including columns
outside any exterior-reachable set. The
[normal-form package](base122-carry-normal-form.md) independently
reconstructs the entire table.

### 5.1 Exceptional symbols and the normalized equation

Digit legality implies
$A=\lfloor(x+a)/122\rfloor$ and $d=\lfloor(x+D)/122\rfloor$.
Their inequality is possible only at $x=121$; there $A=a,D=d$, and
$A\ne d$ forces $a+d=1$, hence $u+v=121$. Similarly $E\ne f$
requires $u+v=121$. When $A=d$,
$u+v=2x+a+D-244d$; equality to 121 forces $a+D=1$ and
$x=60+122d\in\{60,182\}$.

Thus the exceptional alphabet is exactly ${60,121,182}$. There are
488 columns of each type: $x=60$ with only $E\ne f$; $x=121$
with only $A\ne d$; $x=121$ with both inequalities; and $x=182$
with only $E\ne f$. Every exception has next pending digit 0 or 121.

Define $r=k+e-f$ and $r'=\mathrm{high}+E-F$. Subtracting the second
addition equations gives
$\mathrm{high}-\mathrm{low}=F-e+122(E-f)$. Substitution in (15) yields
the exact identity

$$
y=242-r-r'+123(E-f),\qquad -1\le r,r'\le122.            \tag{16}
$$

When $A=d,E=f$, the additional identities are

$$
\mathrm{high}-D-F=2x+a-244d-122f,\quad
y+D=242-2x-k-a-e+244d+122f.                             \tag{17}
$$

The scalar $r$ does not determine a complete carry column; the bits
and exceptional defect remain necessary.

### 5.2 A first interface for every temporal period

Consider any positive-period temporal cycle of root columns, with
$y_t=x_{t+1}$ cyclically. All root inputs satisfy $x_t\ge121$, so
all outputs do too. At a root $A=d=1$. The only possible second-carry
exception has $x=182,f=1,D=0,E=0,F=1$, giving $y=111$. No root accepts
that next input. Therefore every temporal cycle uses generic columns.
With $z=x-121,z'=y-121$, equations (15)--(17) reduce to

$$
z'=113-2z+121f-D,\qquad
q'=(1,D,f,F,2z-1+D+F-122f),\qquad r'=112-z'.             \tag{18}
$$

Of 486 root columns, 450 also have $y\ge121$. Their symbol graph has
exactly one cyclic strongly connected component: 105 symbols and 400
carry-labelled arcs. In $z$ coordinates its vertices are

$$
\{0,\ldots,112\}\setminus\{27,57,58,59,60,73,87,88\}.
$$

Every closed walk, of any positive period, lies in this component.
Conversely, a labelled closed walk supplies one compatible exterior
column at each temporal phase. This converse stops at the **first
spatial interface**: no second column or finite center follows from it.

## 6. Invariants, periodic exteriors, and limitations

### 6.1 An exact obstruction to additive conservation

Let $V$ be a real lookup function on all 1952 rows and $W$ one on all
243 symbols. Suppose

$$
V(q')+W(y)-V(q)-W(x)=0                                 \tag{19}
$$

for every legal raw column. Its integer matrix has 2195 variables.
Repeated indices cancel, including modulo two. The certificate supplies
2193 original column equations independent over $\mathbf F_2$.
Consequently an integer minor of order 2193 is odd and nonzero, giving
real rank at least 2193. The two independent solutions with separately
constant $V$ and $W$ give rank at most 2193. Hence the real kernel
has dimension exactly two: every solution has both functions constant.

This excludes precisely the raw-column additive ansatz (19). It does
not exclude invariants on reachable subsets, image-language restrictions,
correlated temporal tuples, or multiple neighboring columns.

For the inequality
$V(q')+W(y)\le V(q)+W(x)$, equal row values imply symbol inequalities;
directed symbol cycles force equality. Equal symbol values similarly
induce row inequalities and row-cycle equalities. Alternating these
deductions produces numbers of row/symbol classes

$$
(1924,124),\ (565,112),\ (477,2),\ (21,2),\ (21,2).
$$

A 1932-row class contains both roots; 20 other rows remain singletons.
The symbol classes are $\{0,242\}$ and $\{1,\ldots,241\}$.
These are necessary equalities, not a characterization of every feasible
potential. For example, row $(0,1,0,1,0)$ has a local $121\to121$
self-column and the same forced $V$ value as the roots, yet it is
absent from the root-reachable live period-one graph. Local equality
classes do not establish dynamical connectivity.

### 6.2 What the completed period census proves

The earlier [periodic-interface theorem](base122-periodic-interfaces.md)
fully explores spatial carry graphs for temporal periods $1\le p\le9$.
Every infinite path from an exterior root emits the same eight-pair word
at every temporal phase,
$S_{122}=P\overline P$, where $P=(199,109,129,116)$ and
$\overline P=242-P$. This result concerns whole spatial continuations,
unlike (18), but has a bounded temporal-period range.

Let $J$ complement retained digits and $U(C)=P[J(C)]$. The
[padding-rank theorem](base122-padding-rank.md) proves that the number
of removable $U$ blocks is nonincreasing under $\widehat F$ on its
[exact image language](base122-center-images.md), which contains every
actual output. Rank is bounded by $\lfloor n/8\rfloor$. If rank is
$r$, a return after $p\le9$ maps cannot preserve the first
$4(r+1)+D_p+1$ radial pairs once width supplies them; $D_p$ is the
maximum dead spatial rank of the corresponding complete graph.

Any hypothetical infinite orbit from a finite seed therefore cannot
have a coordinatewise eventually $p$-periodic exterior for $p\le9$.
For each fixed radius, eventual periodicity would give such a return;
choose a radius exceeding the fixed rank obstruction. The stabilization
time may depend on radius. Aperiodic exteriors and larger periods remain
open. The first-interface theorem does not remove this period cutoff.

### 6.3 Failed approaches retained as research evidence

A tempting base-122 contraction argument fails algebraically. For a
periodic temporal shift $T$, eliminating the radial input gives

$$
\begin{aligned}
(2I+T)k'={}&484-2k-2e-244f+T(a-122d-122f)\\
           &+244E+2F+T(D-122A+F).
\end{aligned}                                                    \tag{20}
$$

Although $2I+T$ is invertible, its pending-digit transfer has spectral
magnitudes $2/|2+e^{i\theta}|$, ranging from $2/3$ to 2. The
alternating mode at even period expands by two. This defeats an
unconditional contraction argument; it does not show that the expanding
real mode satisfies the Boolean digit constraints. Inner exceptional
columns also occur in retained necessary histories, so removing all
exceptions after their exterior exclusion is unjustified.

On the odd-base route, pulling the necessary stationary basin backward
once is insufficient: base 1535 has a nonempty width-719 preimage of
that basin, although no actual source of that width reaches $S$.
Later center compatibility fails. Theorem 1 avoids this inference by
checking every short entry horizon and retaining actual residual dynamics.

Exploratory higher-valuation scouts through base 30001 examined 125
qualifying bases and 506 nonzero intervals. Only 3507 and 22155 retained
double predecessors, for lengths one and three. Further producer scouts
in 22155 suggest additional extinction bounds, but provide neither the
independent certificate nor literal center required for a theorem here.
A proposed uniform valuation-three extinction window also failed:
nonempty affine parameter domains survive beyond the base-3507 cutoff.
This is not evidence of an actual fifth-entry source. Finally,
[two-critical reset observations](odd-two-critical-reset-observations.md)
find 64 incoming states in each of the three valuation-two control bases
887, 1455, and 1983, where the single-critical argument uses 16. These
bounded observations do not establish the enlarged reset uniformly;
the old reset cannot simply be imported.

## 7. Evidence, reproduction, and open questions

Three evidence levels should remain distinct. Theorem 1 is an unbounded
written deduction from the linked parameter lemmas. Its finite controls
check all four short-entry horizons in eleven eligible bases: 44 empty
source languages obtained through 110 exact finite pullbacks. These
controls audit implementation rather than extrapolate a universal law.
Base 3507 and the base-122 raw relation are finite exhaustive calculations
with independently reconstructed complete certificates. Broader scouts
and failed parameter extensions are exploratory observations.

The focused independent validators are:

```sh
python3 -B scripts/validate_odd_single_critical_growth.py
python3 -B scripts/validate_odd_higher_valuation_entries.py
python3 -B scripts/validate_base122_carry_normal_form.py
```

Their topic documents link producers, artifacts, reports, and focused
tests. Certificates bind mathematical premises and implementation sources;
the new packages preserve the 3544 non-overview bindings of the frozen
[periodic checkpoint](../results/periodic_checkpoint_verification.json).
Complete layer comparisons, exact integer arithmetic, alternate column
derivations, and independent graph/rank procedures reduce dependence on
one implementation. Hash preservation establishes provenance, not
mathematical correctness by itself. No proof-assistant formalization or
literature-priority claim is made.

The most direct odd-base questions are whether higher valuations admit
parameter-uniform depth obstructions, how two critical sites interact,
and whether different growth words escape the stationary-block bound.
The base-3507 witness shows why finite centers must accompany proposed
extensions. The most direct base-122 question is how the unrestricted
first-interface recurrence constrains the next spatial columns while
retaining exceptional symbols and correlated carry bits. Potentials
with spatial memory or restricted image-language domains remain viable
because the rank obstruction addresses only (19).

For the original Lychrel objective, any successful new construction must also
connect its auxiliary orbit to canonical reverse-and-add and prove
palindrome avoidance for every step. The results recorded here narrow
several proposed self-similar mechanisms and provide exact benchmarks
for the next constructions. They do not decide unrestricted survival in
the auxiliary systems studied here or supply a new ordinary Lychrel
construction. The repository separately contains an
[ordinary Lychrel family in base 4073906](base4073906-shell-family.md);
the present results neither replace that proof nor settle the decimal
existence question.
