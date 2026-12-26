# Repeated normalized core images

**English** · [简体中文](repeated-core-image-languages.zh-CN.md) · [Topic index](topics.md)

## 1. Results and exact scope

The [one-image language](core-exact-image-language.md) can be composed
with the core map. Every **fixed number** of normalized predecessor
steps has an exact finite recognizer in folded digit-pair encoding.
This gives necessary conditions for cycles without fixing their period.
The construction retains both additions, the predecessor language,
their shared carries, and their unequal input/output widths.

There is a particularly small second-image result. In every even base
$b\ge4$, five raw padding states suffice, and

```math
W\in L_2\quad\Longleftrightarrow\quad E^3(W)\in F(L_1).
\qquad\text{(1)}
```

For width two this yields a uniform strict obstruction:

```math
\boxed{\quad(d-1,d)\in L_2\quad\Longleftrightarrow\quad
4\nmid d,\qquad 1\le d<b,\ b\text{ even}.\quad}
\qquad\text{(2)}
```

Here digits are written most significant first. All these words belong
to $L_1$. In bases 14, 20, 24, and 36, complete third-image recognizers
also reject the width-two word `01`, which belongs to $L_2$.
Known binary and base-26 recurrent cores survive all three filters.
The fixed four-digit word `1321` is a stronger uniform witness: in
every even base at least four it passes the first-image, endpoint, and
base-plus-one tests, but has no second normalized predecessor.

The finite-state theorem applies separately at each fixed predecessor
depth. It gives neither a uniform padding bound over arbitrary depths
nor stabilization of the image sequence. No conclusion about all
trajectories, unrestricted Lychrel numbers, or absence of cycles at
every core width follows from these computations.

## 2. Raw and normalized domains

Words retain their declared width, including leading zeros. Let $R_n$
reverse a width-$`n`$ word and let $E(W)=(b-1)W0$. For input $V$ of width
$m$, the raw map is

```math
Z=V+bR_m(V)+b-1-b^m,\qquad
F(V)=Z+R_{m+1}(Z)+1.
\qquad\text{(3)}
```

Both inequalities $`0\le Z<b^{m+1}`$ and $`F(V)<b^{m+1}`$ are required.
Thus $F$ is a partial map from width $m$ to width $m+1$.
Normalization removes every possible exterior $(b-1),0$ pair. Put
$N(V)=\mathrm{normalize}(F(V))$ on normalized inputs in its domain.
The earlier domain-preserving identity

```math
F(E(V))=E(F(V))\qquad\text{(4)}
```

means that either both sides are defined or neither is defined.

Let $I_0$ be all normalized words, $`I_{k+1}=N(I_k)`$, and define the
padding-closed language

```math
L_k=\{W:\mathrm{normalize}(W)\in I_k\}.
```

Then $`I_{k+1}\subseteq I_k`$. Every member of a normalized cycle lies
in every $I_k$, since its cycle supplies arbitrarily many predecessors.
That statement does not assert that every initial word of an infinite
forward orbit has an arbitrarily long backward history.

The exact raw characterization used by the program is

```math
L_{k+1}=\{W:\exists s\ge0,\ \exists V\in L_k,
\ F(V)=E^s(W)\}.
\qquad\text{(5)}
```

For necessity, a normalized predecessor produces a padded version of
the normalized target; pad the predecessor further if the requested
representative $W$ already has additional padding. For sufficiency,
normalize the raw predecessor and use (4). This explains why raw image
membership and normalized image membership must not be interchanged.

## 3. The delayed folded transducer

Suppose a finite deterministic folded recognizer for $L$ has state $q$,
initial state $q_0$, pair transition $\delta_L(q,(l,h))$, and a center
test for either a single digit or the empty center. The output width of
$F$ is one larger than its input width. Consequently the low digit of
an input pair becomes known one radial layer before its high partner.

The second addition in (3) has exterior carries $(\alpha,\beta)=(1,0)$.
Its output digits determine its next carry pair uniquely, by the
existing H-image recognizer. If the output pair is $(l,h)$ and the
next carries are $(\alpha',\beta')$, then the intermediate digit sum is

```math
S=Z_l+Z_h=l-\alpha+b\alpha'.\qquad\text{(6)}
```

These second-addition carries are common to all possible predecessors.
The raw nondeterministic state is either a start sentinel, or

```math
\rho=(d,c_l,c_r,q),\qquad\text{(7)}
```

where $d$ is the delayed input low digit, $`c_l,c_r`$ are first-addition
carries, and $q$ is the predecessor recognizer state. Keeping $d$ is
essential: synchronously pairing input and output digits would lose
the one-column shift in (3).

### 3.1 First output pair

Choose the input low digit $d$ and the inward high carry $`c_r\in\{0,1\}`$.
The first and last columns of the first addition give

```math
c_l=\left\lfloor\frac{d+b-1}{b}\right\rfloor,
\quad Z_l=(d+b-1)\bmod b,
\quad Z_h=d+c_r-1.
\qquad\text{(8)}
```

Require both intermediate digits to be legal and $`Z_l+Z_h=S`$.
The resulting raw state is $`(d,c_l,c_r,q_0)`$. The top-column subtraction
of one in (8) accounts for the $-b^m$ in (3); it is not an assumed digit
of the input.

### 3.2 Interior output pair

From $`(d,c_l,c_r,q)`$, choose the previous input high digit $y$ and
advance $q'=\delta_L(q,(d,y))$. A rejected pair contributes no path.
Let the next input low digit be $x$ and put $P=x+y$. For candidate
new first carries $`c_l',c_r'`$, the forward equations are

```math
Z_l=P+c_l-bc_l',\qquad Z_h=P+c_r'-bc_r.
\qquad\text{(9)}
```

Adding and solving gives

```math
2P=S-c_l-c_r'+b(c_l'+c_r).\qquad\text{(10)}
```

Require integer $P$, legal digits in (9), and $`x=P-y\in\{0,\ldots,b-1\}`$.
The successor is $`(x,c_l',c_r',q')`$. Equation (10) is an optimization:
the independent validator enumerates $x,y$ and evaluates the forward
columns (9), rather than using the inverse formula.

For $L=L_k$, $k\ge1$, every accepted word is also an H image. Its H
carry pair limits $y$ to at most two options. The implementation uses
that restriction, then still applies the complete predecessor-language
transition. A general folded language could instead enumerate all $y$.

### 3.3 Centers and degenerate widths

When the output has even width, require $\alpha=\beta$. The input has
one unpaired center digit $d$, so require $`c_l=c_r`$ and acceptance of
the center $d$ by the predecessor state $q$.

When the output has odd width and center digit $e$, the input has a
remaining pair $(d,y)$. Advance the predecessor recognizer by this pair
and require its empty-center test to accept. The intermediate center is

```math
Z_{\mathrm{mid}}=2y+c_l-bc_r,
```

which must be a base digit, and the output must satisfy

```math
e=2Z_{\mathrm{mid}}+\alpha-b\beta.\qquad\text{(11)}
```

For output width one, a sentinel path comes from empty input. Directly
substituting $m=0,V=0$ into (3) gives $Z=b-2$ and output $2b-3$.
Only $b=2$ keeps that output within one digit; the predecessor language
must also accept empty input. Empty output always rejects.

Every accepted path specifies the actual input digits and all shared
carry columns, and every valid scalar predecessor induces one such
path. These endpoint, interior, and center conditions therefore prove
necessity and sufficiency for the raw transducer.

## 4. Finite normalization at each fixed image depth

For an exterior E pair, $(l,h)=(0,b-1)$, the second-addition carries
remain $(1,0)$ and (6) gives $S=b-1$. Build the directed graph of raw
states reached from the sentinel by zero or more transitions with that
sum. If the predecessor recognizer has $`|Q|`$ states, at most

```math
1+4b|Q|\qquad\text{(12)}
```

raw states are possible. Hence this graph is finite. Let $K$ be its
largest shortest-path distance from the sentinel. Then
$`K\le4b|Q|`$, and every reachable raw state has a prefix of at most $K$
padding pairs.

Here $Q$ includes every state reachable in the predecessor recognizer
under arbitrary folded digit pairs. It is not merely the predecessor's
own raw padding graph: predecessor states occurring during a new
padding closure can already have read non-padding input pairs.

Initializing the subset recognizer with **all** these reachable states
recognizes the union over all padding lengths in (5). There are at most
$`4\cdot2^{1+4b|Q|}`$ deterministic carry/subset states; this coarse bound
is only a finiteness argument, not a practical complexity estimate.
Induction therefore gives a finite folded recognizer for every $L_k$.

If $L$ is E-invariant, this also gives an exact sufficient-padding test:

```math
\exists s\ge0:\ E^s(W)\in F(L)
\quad\Longleftrightarrow\quad E^K(W)\in F(L).
\qquad\text{(13)}
```

Indeed a successful path can start at the same raw state after some
$s\le K$ padding pairs. Its predecessor can then be padded $K-s$ more
times; E-invariance and (4) preserve its language and domain membership.
This proves the right side. The converse is immediate.

The BFS value $K$ is a sufficient bound. It need not be the smallest
padding length that gives the same accepted language: several raw
states can have identical continuation languages. Neither (12) nor
(13) gives one bound valid for all predecessor depths. The rapidly
growing computed third-layer graphs make that distinction material.

The implementation refuses membership queries when graph closure hits
a cap. A partial graph gives a partial search record, not a complete
negative certificate.

## 5. The uniform five-state second-image graph

Let $b=2q\ge4$. In the first-image recognizer, write
$Q_0=(1,0,15)$ and $Q_1=(0,1,15)$; the mask 15 contains all four
first-layer carry pairs. The complete second-image padding graph is:

| Raw state | Definition | Successors at $S=b-1$ |
| --- | --- | --- |
| Start | sentinel | A, B |
| A | $(0,0,1,Q_0)$ | A, B |
| B | $(q,1,1,Q_0)$ | C |
| C | $(b-1,1,0,Q_1)$ | C, D |
| D | $(q-1,0,0,Q_1)$ | A |

Here is an explicit derivation rather than extrapolation from sampled
bases. The first-column equations (8) give exactly A and B. At $S=b-1$,
equations (9)--(10) give these interior possibilities:

| First outer carries | $(P,\text{first inner carries})$ |
| --- | --- |
| 01 | $(b-1,01)$, $(3q-1,11)$ |
| 11 | $(3q-1,10)$ |
| 10 | $(q-1,00)$, $(b-1,10)$ |
| 00 | $(q-1,01)$ |

The full mask 15 remains full at every intermediate pair sum
$1\le S\le2b-3$, by substitution in the one-image carry equations.
For A, the predecessor pair has low digit zero in state $Q_0$, so
its only high digit is $b-1$ and its state stays $Q_0$. Subtracting
that high digit from the two values of $P$ gives A and B.

For B, its possible predecessor high digits are $q-1,q$. Only $q$
keeps the new low digit at most $b-1$, yielding C. The predecessor
intermediate sum is $q-1$, which is in the mask-preserving interior
because $q\ge2$. For C, its only predecessor high digit is zero and
the state stays $Q_1$, yielding D and C. For D, the high options are
$q-1,q$, and only $q-1$ keeps the new low nonnegative, yielding A.
The predecessor intermediate sum is $3q-1$, also in the interior
when $q\ge2$.

The graph has eight edges. Its maximum shortest distance is three
(D is reached by Start, B, C, D), so (13) proves (1). Combining this
with the one-image bound gives a useful two-step raw representation:
for normalized $W$ of width $n$,

```math
W\in L_2\quad\Longrightarrow\quad
F^2(V)=E^6(W)\quad\text{for some }|V|=n+10.
\qquad\text{(14)}
```

First choose $U\in L_1$ with $F(U)=E^3(W)$, so $`|U|=n+5`$.
Then choose $V$ with $F(V)=E^3(U)$, so $`|V|=n+10`$; apply (4).
The converse also holds: normalizing $F(V)$ gives the necessary
one-image predecessor of $W$.

Binary is an explicit exception to this five-state graph. There,
$q-1=0$ and $3q-1=2$ are extreme sums, so the full-mask argument fails.
Its complete second-image graph has 17 states, 28 edges, and sufficient
padding bound seven. This does not contradict the one-image binary
padding bound of three; the predecessor restrictions have changed.

## 6. Exact two-digit classification

The H carry equations and the full first-layer mask show that the
width-two words in $L_1$ are precisely $(d-1,d)$, $`1\le d<b`$.
Their second-layer carries end at 00 and their intermediate sum is
$S=d-1$. An even output center requires equal first carries. Apply
this to each source of the five-state table:

| Starting raw state | Accepted values of $d$ |
| --- | --- |
| Start | $d\equiv2\pmod4$ |
| A | $d\equiv2\pmod4$ |
| B | $d$ odd |
| C | $d\equiv2\pmod4$ |
| D | none |

For Start, the first columns give a one-digit input $u=d/2$. It must
be odd to belong to $L_1$, giving exactly $d\equiv2\pmod4$.
For A, the completed input high digit is $b-1$ and the only possible
equal first carries are 11. The remaining input center is again $d/2$
in state $Q_0$, which accepts exactly odd center digits.

For C, the completed high digit is zero, the equal first carries must
be 00, and the center is $(d-2)/2$ in state $Q_1$, which accepts even
center digits. This again gives $d\equiv2\pmod4$.

For B, the equal first carries must be 11. Equation (10) becomes
$P=b+(d-3)/2$, which requires odd $d$. Choose
$`y\in\{q-1,q\}`$ with the same parity as $P$. Then $x=P-y$ is an even
legal digit. After predecessor pair $(q,y)$, the carry state is either
00 or 01 with full mask; either accepts that even center. Thus every
odd $d$ is attained, not merely permitted by a necessary parity test.

For D, equal first carries can only be 00 and $P=(d-1)/2$. Since
$y\ge q-1$, nonnegative $x=P-y$ is possible only at $d=b-1$,
$y=q-1$, $x=0$. The predecessor state then has carries 10 and rejects
the even center zero. Hence D contributes nothing.

The union proves (2) for even bases at least four. In binary the sole
case is $d=1$; the normalized cycle `01` to `101` to `01` supplies
arbitrarily many predecessors, proving that case as well.

This defeats a plausible shortcut: $L_2$ is not $L_1$ intersected with
the existing endpoint condition and the base-plus-one checksum. In
base 14, the word `34` has value 46, permitted low digit four, and
$46\equiv1\pmod{15}$, but fails (2). In base 24, the word with digits
$(11,12)$ has value 276, permitted low digit twelve, and
$276\equiv1\pmod{25}$, but also fails (2). Exploratory first witnesses
in bases 20 and 36 were width-four values 9241 and 50617, respectively.
The ordering was the existing generator order, not increasing integer
order; no minimality claim is made for these witnesses.

### 6.1 A universal four-digit obstruction

The last two exploratory values are the same digit word `1321`. In
fact, for every even $b=2q\ge4$,

```math
\boxed{1321_b\in L_1\setminus L_2.}\qquad\text{(15)}
```

Its first-image recognizer goes through states $(0,1,11)$ and
$(1,1,13)$ after its outer and inner digit pairs, then accepts the
empty center. These masks follow by direct substitution at sums zero
and $b+2$. Its low digit one is always in the endpoint ladder, its high
digit is also one, and its value obeys

```math
b^3+3b^2+2b+1\equiv-1+3-2+1=1\pmod{b+1}.
```

For the second-image recognizer, the outer pair $(l,h)=(1,1)$ has
intermediate sum zero. Applying (8)--(10) to the five padding states
leaves exactly

```math
\{(1,1,0,(1,0,15)),\ (q,1,1,(0,0,15)),\;
  (q-1,1,1,(0,1,15))\}.
\qquad\text{(16)}
```

The sentinel gives the first state. A gives that same state: its
predecessor high digit is $b-1$, $P=b$, and the new first carries are
10, leaving new low digit one. B gives the other two, with $P=b-1$
and predecessor high digit $q-1$ or $q$. C cannot produce two zero
intermediate digits with its first carries 10. D would require $P=0$
but a positive predecessor high digit, so it also contributes nothing.

The inner output pair $(2,3)$ has second-layer carries 01 to 11 and
intermediate sum $b+2$. From the first state in (16), only first
carries 01 are possible: $P=q$, predecessor high digit zero or one,
and predecessor mask 11. From the second state, only first carries
11 survive: $P=3q$, and predecessor high digit $q+1$ is forced by
the bound on the new low digit. The third state would give a new low
digit at least $b$, so has no successors. The exact final subset is

```math
\{(q,0,1,(0,0,11)),\ (q-1,0,1,(0,1,11)),\;
  (b-1,1,1,(0,1,15))\}.
\qquad\text{(17)}
```

The first two states fail the even-center first-carry equality.
The last has equal carries, but its predecessor center $b-1$ is odd
and the predecessor carry state 01 accepts only even centers in an
even base. All paths reject, proving (15) at every width-independent
padding depth. This counterexample does not depend on a missing
endpoint-ladder digit divisible by four.

## 7. Complete third-image graphs and bounded failures

The following closures are complete and all their edges were audited
by independent forward column enumeration:

| Base | Image depth | Raw padding states | Edges | Sufficient padding bound $K$ |
| --- | --- | --- | --- | --- |
| 2 | 2 | 17 | 28 | 7 |
| 2 | 3 | 859 | 1371 | 31 |
| 14 | 2 | 5 | 8 | 3 |
| 14 | 3 | 7431 | 11769 | 99 |
| 20 | 2 | 5 | 8 | 3 |
| 20 | 3 | 1941 | 3050 | 45 |
| 24 | 2 | 5 | 8 | 3 |
| 24 | 3 | 1939 | 3047 | 45 |
| 26 | 2 | 5 | 8 | 3 |
| 26 | 3 | 8391 | 13209 | 135 |
| 36 | 2 | 5 | 8 | 3 |
| 36 | 3 | 1941 | 3050 | 45 |

Initial budgets were 5000 discovered raw states and two seconds,
checked between complete source-state expansions. Third-layer base 14
stopped after discovering 5002 states and expanding 4857; base 26
stopped at 5001 discovered and 4984 expanded. A targeted follow-up
raised only those third-layer budgets to 20000 states and ten seconds,
which completed both closures. The finite recognizer reduction, not
a larger return radius, justified this small follow-up.

Fourth-layer probes at the original budgets remain incomplete in all
six bases. The stored reproducible run records 852 discovered and 533
expanded binary states, five discovered and two expanded states in
bases 14 and 26, and nine discovered and five expanded states in
bases 20, 24, and 36. Some individual expansions exceed the nominal
time budget; caps are checked only between expansions. Earlier binary
timing gave 849 discovered and 531 expanded states. Such wall-clock
differences are expected and carry no mathematical conclusion.

Before writing the durable survey, a five-second-per-base membership
probe sampled first-image words at widths two through four, restricted
to the endpoint ladder and base-plus-one checksum. It tested only
second-image members, with time checked after each membership query:

| Base | Tested $L_2$ members | Accepted by $L_3$ | First rejected $(\text{width},\text{value})$ |
| --- | --- | --- | --- |
| 14 | 4 | 3 | $(2,1)$ |
| 20 | 14 | 7 | $(2,1),(2,43),(2,85)$ |
| 24 | 14 | 8 | $(2,1),(2,51),(4,1)$ |
| 36 | 14 | 8 | $(2,1),(2,75),(2,149)$ |

All four scans stopped by time, with elapsed durations about 5.2 to
5.7 seconds. These sample counts are not complete-width population
counts. The durable survey separately checks the common exact witness
`01` in each base, using the completed third-layer recognizer.

The controls include binary cores `(width,value)` equal to $(2,1)$,
$(3,5)$, and $(8,115)$, and base-26 cores $(3,4427)$ and $(4,239707)$.
All belong to $`L_1,L_2,L_3`$. This protects against a construction that
incorrectly removes every known cycle.

## 8. Reproduction and implementation audit

Run from the repository root:

```sh
python3 scripts/probe_repeated_core_images.py
python3 scripts/validate_repeated_core_images.py
python3 -m unittest discover -s tests -p test_repeated_core_images.py -v
```

The survey writes `results/repeated_core_images.json` and the complete
graph certificates in `results/repeated_core_image_graphs.json.gz`.
The validator writes `results/repeated_core_image_validation.json`.
Its independent and compositional checks include:

- 434437 exhaustive raw-output comparisons with scalar $F$, bases two
  through ten, output widths at most six and populations at most 150000.
  The comparison enumerates every predecessor accepted by $L_1$ and
  every possible output in each declared population.
- All 22544 states and 35564 edges of the twelve complete padding graphs,
  by forward input-digit enumeration, followed by a fresh BFS of every
  stored shortest distance. Third-layer checks use the already audited
  second-layer recognizer for the predecessor state.
- 3278 additional exhaustive raw-output comparisons for depth three
  in the selected bases, at output widths at most three and populations
  at most 1500.
- 28803 exhaustive checks each of $`L_2\subseteq L_1`$ and E-invariance,
  bases two through ten, widths zero through four, population cap 10000.
- 2500 width-two classifications in every even base through 100, and
  the exact five-state table and both exact `1321` intermediate subsets
  in every even base from four through 100.

The tests also check known recurrent controls and that an incomplete
closure cannot answer membership or be used as a predecessor language.
Finite validation supports the implementation; the column derivation
and finite-state argument establish the all-width statements.

The next useful theoretical target is a compact invariant or equivalent
state quotient for the descending languages. Completing larger raw
graphs alone would not resolve the missing arbitrary-depth argument.
