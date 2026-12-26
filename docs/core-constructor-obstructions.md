# Why finitely many source cores do not suffice in base 146

**English** · [简体中文](core-constructor-obstructions.zh-CN.md) · [Topic index](topics.md)

The universal run lifts and two-source wrappers do not form a complete
construction system in every accepting base, even when arbitrary finitely
many source cores, source phases, and padding normalization are allowed.
Base 146 has infinitely many primitive returning cores with no nonempty
proper word border. Every nontrivial output of the older constructors has
such a border after primitive normalization. Each member of the displayed
infinite family therefore requires its own seed root in that system.

The complete base-146 language is nevertheless described by a finite
literal grammar: eight junctions and eighteen paths cover all 48 useful
carry states and all 58 useful edges. Its exact counting series is

```math
\boxed{T_{146}(x)=\frac{x^5}{1-x-x^{13}-x^{14}}.} \qquad\text{(1)}
```

This is certified at every width by 48 exact polynomial identities, not
by extrapolating initial coefficients. The same grammar supplies a new
asymmetric context operation preserving every accepted core. Its separate
arithmetic treatment is in [Fixed core contexts](fixed-core-contexts.md).

These results concern the exact two-core-map return architecture. They
neither classify all Lychrel numbers in base 146 nor resolve the decimal
problem. No mathematical novelty claim is made.

## 1. The targeted comparison and the failed single-source hypothesis

The previous [complete composition codec](shared-core-codec.md) works in
bases 26, 1010, and 1106. Its shortest source has width $\ell$, its two
code symbols have weights 1 and $2\ell+3$, and its counting series is
$x^\ell/(1-x-x^{2\ell+3})$.

To test extension beyond those bases, this checkpoint examines exactly
the five previously known accepting bases 2, 50, 98, 146, and 1286. Their
complete four-carry graphs are regenerated to closure and independently
checked. Previously saved graphs and arithmetic summaries are retained
unchanged and source-hash bound.

| Base | Reachable states | Useful states | Useful edges | Minimum width $\ell$ | First differing width | Actual count | Single-source formula |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 128 | 62 | 88 | 2 | 4 | 2 | 1 |
| 50 | 1814 | 174 | 200 | 7 | 17 | 2 | 1 |
| 98 | 18732 | 818 | 880 | 14 | 36 | 2 | 1 |
| 146 | 588 | 48 | 58 | 5 | 19 | 4 | 3 |
| 1286 | 8532 | 184 | 202 | 7 | 33 | 12 | 11 |

The table compares counting laws. It does not by itself classify the
closure of every possible choice of multiple sources. In particular,
seeing an additional primitive word does not prove that two or three
seeds will suffice. The all-width argument below shows that **no finite
number** will suffice in base 146 with the older constructors.

Each graph has a cap of 50,000 discovered states and 20 seconds, checked
between complete state expansions. All five graphs close before either
cap. An incomplete exploration raises an error and emits no theorem.
There is no core-width cutoff in a completed graph. Literal comparisons
and normal-form checks have separate finite bounds stated in Section 8.

## 2. Exact return, words, and four fixed literals

Words are written most significant digit first. Their stated widths are
preserved. In base $b$, put $M=b-1$ and let $R_n$ reverse exactly $n$
digits. For a width-$`n`$ word $C$, the raw core map is

```math
Z=C+bR_n(C)+b-1-b^n,\qquad
\Phi(C)=Z+R_{n+1}(Z)+1. \qquad\text{(2)}
```

Both stages must fit width $n+1$. Let $\mathcal T$ be the complete
language with all required stages valid and

```math
\Phi^2(C)=MC0. \qquad\text{(3)}
```

For the remainder of the proof, $b=146$ and $M=145$. The shortest core,
its raw image, and two extra context literals are

```text
W = [36,10,92,9,37]
F = [72,92,59,58,91,73] = Phi(W)
A = [36,82,112,49,55,72]
B = [72,55,50,111,81,37]
```

Here $`|W|=5`$ and $`|F|=|A|=|B|=6`$. Let $\overline C$ complement
every digit to 145, let $C^-$ delete its final digit, and put
$\beta=0\overline W$. The useful initial states emit final low digits
$0$, $37$, $37$, and $73$. The two different quarter-type initial
states are a structural difference from the previous seven-junction
grammar.

## 3. A complete eight-junction literal grammar

Name the junctions $D,P,X,Q,U,Y,R,E$. These names denote carry states;
the table below records their exact ten fields in the original recurrence
convention.

| Role | Carry state | Useful initial state |
| --- | --- | --- |
| $D$ | `(0,72,0,1,1,0,0,0,1,0)` | no |
| $P$ | `(0,145,0,1,1,0,0,1,1,0)` | final digit 0 |
| $X$ | `(37,72,1,0,0,0,1,1,1,0)` | final digit 37 |
| $Q$ | `(37,73,1,0,0,1,1,1,1,0)` | final digit 37 |
| $U$ | `(72,0,0,0,0,1,1,0,0,1)` | no |
| $Y$ | `(73,145,1,1,1,0,0,1,1,0)` | final digit 73 |
| $R$ | `(145,0,1,0,0,1,1,0,0,1)` | no |
| $E$ | `(145,73,1,0,0,1,1,1,0,1)` | no |

For a path with left literal $L$, right literal $R_0$, and target $J$,
the full continuation is $`L K_J R_0`$, where $K_J$ is the inner-word
language at the target junction. A terminal entry supplies an alternative
word at the source, ending partway along the path. A dash means no such
terminal. The complete path table is:

| Source | Target | Left literal | Right literal | Terminal word |
| --- | --- | --- | --- | --- |
| $D$ | $P$ | $M$ | $0$ | — |
| $D$ | $Y$ | $M$ | $73$ | — |
| $P$ | $P$ | $M$ | $0$ | — |
| $P$ | $X$ | $M$ | $37$ | — |
| $P$ | $Q$ | $M$ | $37$ | — |
| $P$ | $Y$ | $M$ | $73$ | — |
| $X$ | $E$ | $W$ | $MW^-$ | $W^-$ |
| $Q$ | $P$ | $A$ | $0B^-$ | — |
| $U$ | $P$ | $\overline F$ | $0\overline F^-$ | $\overline F^-$ |
| $U$ | $E$ | $B$ | $MA^-$ | — |
| $Y$ | $D$ | $\overline B$ | $0\overline A^-$ | — |
| $Y$ | $R$ | $F$ | $MF^-$ | $F^-$ |
| $R$ | $U$ | $0$ | $72$ | — |
| $R$ | $R$ | $0\overline A$ | $M\overline B$ | — |
| $R$ | $D$ | $\beta$ | $\beta$ | $\beta$ |
| $R$ | $R$ | $0$ | $M$ | — |
| $E$ | $U$ | $0$ | $72$ | — |
| $E$ | $R$ | $0$ | $M$ | — |

These are least-language productions: use finitely many continuations,
then a terminal. The full returning-core language is exactly

```math
\boxed{\mathcal T=K_P0\ \sqcup\ K_X37\ \sqcup\ K_Q37
                                 \ \sqcup\ K_Y73.} \qquad\text{(4)}
```

All 48 useful vertices are either the eight junctions or interiors of
exactly one listed path. Every useful ordinary edge is covered exactly
once, for 58 edges in total. No junction accepts at an odd center. All
odd and even center terminations occur at the indicated terminal words;
every even-accepting edge has a useful target and is therefore included.
The saved certificate retains each individual vertex and edge on each
path. These exact coverage conditions, together with the separately
verified complete graph, prove the grammar at arbitrary width.

An accepted word has unique arithmetic carries, so the original graph
paths and this compressed grammar are unambiguous. The terminal and
continuation options of a path have different lengths. Rational counting
does not imply that the unfolded ordinary digit language is regular.

## 4. Exact count certificate and its limitations

For each useful original state $s$, let $G_s(x)$ count its inner words.
Let $o_s$ be its odd-center indicator and $e_s$ the number of even-center
accepting edges from it. The complete graph gives

```math
G_s=o_s+e_sx+x^2\sum_{s\to t\text{ useful}}G_t. \qquad\text{(5)}
```

The solution is unique as a vector of formal power series, since every
recursive term raises degree by two. Set

```math
D(x)=1-x-x^{13}-x^{14}. \qquad\text{(6)}
```

The certificate stores an integer polynomial $N_s$ for each of the 48
useful states, and independently verifies all exact identities

```math
N_s=D(o_s+e_sx)+x^2\sum_{s\to t\text{ useful}}N_t. \qquad\text{(7)}
```

Every polynomial coefficient is checked, including any beyond the
discovery window. Since $D(0)=1$, division is legitimate in formal power
series, and uniqueness in (5) implies $`G_s=N_s/D`$ at all degrees.
The largest numerator degree is 18. Finite coefficients through degree
202 were used to discover candidate numerators; it is (7), not that
window, which proves the result.

The four useful initial numerators are particularly simple:

| Initial role | Numerator |
| --- | --- |
| $P$ | $x^6$ |
| $X$ | $x^4-x^5-x^{18}$ |
| $Q$ | $x^{18}$ |
| $Y$ | $x^5-x^6$ |

They sum to $x^4$. Restoring the already-emitted last digit in (4)
multiplies by $x$, proving (1). Consequently

```math
t_n=\mathbf1_{n=5}+t_{n-1}+t_{n-13}+t_{n-14},
\qquad t_n=0\ (n<0). \qquad\text{(8)}
```

The first counts from widths 18 through 24 are $2,4,6,8,10,12,14$.
The formula counts as compositions of weights 1, 13, and 14, but this
alone does not supply a three-symbol literal codec. Likewise, it does
not prove that adjoining one new source word to the earlier constructors
generates the full language. That latter hope is excluded below.

## 5. A new asymmetric context and infinitely many unbordered words

The four outgoing paths at $P$ and equation (4) give the exact word
identity

```math
K_P=M\mathcal T. \qquad\text{(9)}
```

Restoring the final digit 37 on the $Q\to P$ path gives

```math
K_Q37=A K_P0B=AM\mathcal T0B. \qquad\text{(10)}
```

Thus the operation

```math
\boxed{\mathcal K(C)=AM C0B} \qquad\text{(11)}
```

sends every returning core $C\in\mathcal T$ to a returning core in
the $Q$ primitive branch. It increases width by 14. This conclusion is
an immediate all-width consequence of the complete literal graph.
The independent [fixed-context calculation](fixed-core-contexts.md)
derives its arithmetic phases without assuming the base-146 grammar.

Padding $P(C)=MC0$ preserves the returning language, either by (9) or
by the exact core-map padding identity. Therefore, for every $r\ge0$,

```math
\boxed{U_r=A M^{r+1}W0^{r+1}B\in\mathcal T,
\qquad |U_r|=19+2r.} \qquad\text{(12)}
```

A nonempty proper **border** of a word is a nonempty word that is both
a prefix and a suffix of it. Every $U_r$ has no such border:

* Its first digit is 36 and its last is 37, excluding a border of
  length one.
* A longer border would require the initial pair `(36,82)` to begin
  a proper suffix.
* The only digit 36 other than the first digit of $A$ is the first
  digit of the middle word $W$; there it is followed by 10.
* The digits of $B$, the padding runs, and all other positions in $A$
  and $W$ contain no further 36.

Thus `(36,82)` occurs only at the start of the whole word, proving that
$U_r$ is unbordered for every parameter. This argument is independent
of bounded sample checking.

The first member is

```text
[36,82,112,49,55,72,145,36,10,92,9,37,0,72,55,50,111,81,37]
```

The new context is asymmetric: its left and right constants differ.
That feature allows it to create unbordered cores and explains why it
escapes the repeated-outer-core restriction of the older constructors.

## 6. Primitive normal forms in the complete base-146 language

Put $`\mathcal X=(K_X\cup K_Q)37`$ and $\mathcal Y=K_Y73$.
The graph gives the disjoint decomposition

```math
\mathcal T=\mathcal X\sqcup\mathcal Y\sqcup P(\mathcal T), \qquad\text{(13)}
```

distinguished by last digits 37, 73, and zero. Words in $\mathcal X$
start with 36. Words in $\mathcal Y$ start with 72 or 73. Neither
class begins with 145.

The identity $\Phi(P(C))=P(\Phi(C))$ holds with equivalent map-domain
conditions, as derived in [Longer core returns, Section 1](long-core-returns.md#1-padding-commutes-with-the-partial-core-map).
If $C$ returns, $\Phi(C)$ also returns because
$\Phi^2(\Phi(C))=\Phi(P(C))=P(\Phi(C))$. The map is injective
on returning words: equal images imply equal padded second images and
hence equal original words.

For an input whose last digit is $`d>0`$, the low digit of $Z$ is $d-1$
and its high digit is $d-1+c$, with $`c\in\{0,1\}`$. Hence the image
ends in $(2d-1+c)\bmod146$. For $d=37$, this is 73 or 74, and only
73 occurs among the complete language's endpoints. For $d=73$, it is
145 or zero, and only zero occurs. Padding and commutation handle last
digit zero. Therefore

```math
37\longmapsto73\longmapsto0,\qquad0\longmapsto0. \qquad\text{(14)}
```

Every $Y\in\mathcal Y$ has $\Phi(Y)=P(V)$ for some $V\in\mathcal T$.
Apply $\Phi$ and commute with padding to obtain
$P(\Phi(V))=P(Y)$, so $\Phi(V)=Y$. By (14), $V\in\mathcal X$.
Thus $\Phi:\mathcal X\to\mathcal Y$ is a bijection, and

```math
\boxed{C=\Phi^j(V),\quad j\ge0,\quad V\in\mathcal X,} \qquad\text{(15)}
```

is a unique normal form for every accepted core. One strips all outer
$(145,0)$ pairs, then, if the remaining word ends in 73, applies
$\Phi$ and strips exactly one more pair. Each raw map increases width
by one, so $`j=|C|-|V|`$. Here “primitive” means precisely membership in
$\mathcal X$, or equivalently absence of a returning $\Phi$ predecessor.

Every word $U_r$ in (12) ends in 37 and is therefore primitive. Its
unborderedness cannot be an artifact of choosing the wrong phase or of
discarding fixed-width padding.

## 7. The normalized-border lemma and the no-finite-seed theorem

Allow the following operations on known returning chains:

1. Any core shift $\Phi^j$, insertion or removal of exact outer padding,
   and the primitive normalization (15).
2. Either single run leaf $A_r$ or $B_r$, or any nonempty palindromic
   mixture of run-block symbols, with arbitrary nonnegative extensions.
3. Either universal two-source wrapper, with arbitrary accepted outer
   and inner chains and any nonnegative extension.

The run-leaf names in this list refer to
[run-core-lifts.md](run-core-lifts.md); they are unrelated to the fixed
literal $A$ of Section 2. The wrappers are those proved in
[universal-core-wrappers.md](universal-core-wrappers.md).

**Normalized-border lemma.** Every nontrivial output of operations 2
or 3 has a nonempty proper border after primitive normalization. More
precisely, its border is the primitive normal form of its outer source.

**Proof.** Let the outer source be $C=\Phi^j(V)$ with primitive $V$.
The explicit phase words of all these constructors have the form

```math
O_0=C\,H\,C,\qquad O_2=\Phi(C)\,H'\,\Phi(C), \qquad\text{(16)}
```

where $`O_2=\Phi(O_0)`$. The inner words $H,H'$ need not be the same.
The displayed copies are disjoint and separated by positive length.
This is immediate for both wrapper kinds and for each run block followed
by the original source tail; the last tail supplies the final copy.

If $j=2q$, then $C=M^qV0^q$. Removing $q$ outer padding pairs from
$O_0$ gives

```math
V0^qH M^qV. \qquad\text{(17)}
```

It ends in 37, so by Section 6 it is already primitive. It has border
$V$. If $j=2q+1$, then $C=M^q\Phi(V)0^q$, and the first stripping
leaves a word ending in 73. For its primitive normalization one applies
$\Phi$ and removes one further pair. Since
$\Phi(C)=M^{q+1}V0^{q+1}$, commutation of $\Phi$ with padding and
the second expression in (16) give

```math
V0^{q+1}H'M^{q+1}V. \qquad\text{(18)}
```

Again it ends in 37 and has border $V$. In both cases the final word
has width strictly greater than $`2|V|`$, so the border is proper and
nonempty. The argument allows unequal source widths, every inner core,
arbitrary source phases, and arbitrary permitted run extensions. $\square$

Operation 1 leaves the primitive root unchanged. The empty run mixture
is the identity and also introduces no new root. Therefore an unbordered
primitive core appearing in the closure of a seed set must already be
the primitive root of one of those seeds: it cannot first appear as the
normalized output of a nontrivial constructor.

**No-finite-seed theorem.** For every finite set of accepted base-146
source cores, the closure under operations 1-3 is a strict subset of
$\mathcal T$.

**Proof.** There are only finitely many seed roots. The words $U_r$ are
pairwise distinct primitive roots, by their distinct widths, and every
one is unbordered. The normalized-border lemma prevents any missing
$U_r$ from being generated from other roots. Infinitely many of them
are therefore absent from the closure. $\square$

This also disproves the narrower hope that adding just the first
width-19 obstruction to the shortest source will complete the language.
Adding any finite list merely moves the obstruction farther along the
family. The theorem does not exclude a new finite **operation** such as
$\mathcal K$, nor a finite grammar with auxiliary non-core languages.
Indeed the complete grammar in Section 3 already provides the latter.
Completeness of any smaller selected collection of new context operations
is a separate question; it is not inferred from the rational denominator.

## 8. Reproducible evidence and tests

The new files are

- [Generator](../scripts/certify_core_constructor_obstructions.py) and
  [complete graph certificate](../results/core_constructor_obstructions.json.gz).
- [Independent validator](../scripts/validate_core_constructor_obstructions.py)
  and [saved audit](../results/core_constructor_obstruction_validation.json).
- [Focused certificate tests](../tests/test_core_constructor_obstructions.py).

The independent oracle enumerates all 256 next-carry choices, reconstructs
every edge, and checks graph reachability and coaccessibility. Across the
five bases this checks 29,794 states and 30,838 edges. Outside-in counting
independently checks the recorded width coefficients and first failures.
It also checks all actual words at those first differing widths.

For base 146 it additionally checks exact literal coverage of all 18
compressed paths, all 48 polynomial identities, and the initial numerator
cancellation. Through width 40 it checks all 1,235 core words, their
unique phase normal forms, and 2,470 core images by digit-column arithmetic.
Twenty-one family instances $0\le r\le20$ are checked independently
against the original integer return equations and for literal borders.
There are also 270 constructor audits covering outer phases 0 through 5,
multiple inner and outer cores, both wrappers, single run leaves, and a
mixed run palindrome. Every normalized output has the predicted border.

These finite checks audit implementation and transcription. The infinite
family, the normal form, and the normalized-border lemma are the exact
all-width implications in Sections 3, 5, 6, and 7.

```sh
python3 scripts/certify_core_constructor_obstructions.py
python3 scripts/validate_core_constructor_obstructions.py
python3 -m unittest discover -s tests -p 'test_core_constructor_obstructions.py'
```

The complete graph grammar, constructor definitions, and prior certificates
are SHA256 bound. No earlier frozen artifact, README, or experiment index
is rewritten by these scripts.
