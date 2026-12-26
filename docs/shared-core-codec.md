# Complete constructive core codes in three bases

**English** · [简体中文](shared-core-codec.zh-CN.md) · [Topic index](topics.md)

The exact returning-core languages in bases 26, 1010, and 1106 admit a
canonical code over two symbols of weights 1 and $L=2\ell+3$. Every code
constructs an actual digit word; every accepted core has exactly one
code. This realizes the composition counting formula at the word level.

The proof combines the already certified
[complete literal grammar](shared-core-grammar.md) with the
[universal two-source wrappers](universal-core-wrappers.md). Completeness
is restricted to these three certified languages. The wrappers preserve
returning cores in every base, but their completeness in other bases does
not follow. The result concerns the exact two-core-map architecture, not
all possible reverse-and-add orbits, and makes no novelty claim.

## 1. Definitions and prior results used

All words are most significant digit first. Intermediate leading zeros
are retained. Write $M=b-1$, let $\overline C$ complement each digit to
$M$, and let $\Phi$ be the raw core map. For a width-$`n`$ word of value
$c$, it is computed as

```math
z=c+bR_n(c)+b-1-b^n,\qquad \Phi(c)=z+R_{n+1}(z)+1,
```

with the two width-domain checks. The complete returning-core language
$\mathcal T$ consists of the words satisfying $\Phi^2(C)=MC0$ with
all intermediate widths valid. This is the language certified by the
complete four-carry automata, not a bounded search definition.

The shortest core $W$, its image $F=\Phi(W)$, and its four-phase chain
$(W,Z,F,Y)$ are fixed in each base:

| Base | $\ell=\lvert W\rvert$ | $L=2\ell+3$ | $W$ in decimal digit values |
| ---: | ---: | ---: | --- |
| 26 | 3 | 9 | `[6,14,7]` |
| 1010 | 15 | 33 | `[253,62,898,384,448,851,82,771,82,850,448,384,899,62,253]` |
| 1106 | 12 | 27 | `[276,70,708,73,545,907,907,545,73,707,69,277]` |

The previous complete grammar proves the following facts at all widths:

1. $\mathcal T=\mathcal X\sqcup\mathcal Y\sqcup M\mathcal T0$.
2. $\Phi:\mathcal X\to\mathcal Y$ is a bijection.
3. $\Phi(MC0)=M\Phi(C)0$ and $\Phi^2(C)=MC0$ on $\mathcal T$.
4. Every core is uniquely $\Phi^j(V)$, with $j\ge0$ and
   $V\in\mathcal X$. Such $V$ is called primitive here.
5. $\mathcal X$ ends in $p=(b+2)/4$, $\mathcal Y$ ends in
   $h=b/2$, and the remaining component ends in zero.

In particular,

```math
\Phi(\mathcal T)=\mathcal Y\sqcup M\mathcal T0
                  =\mathcal T\setminus\mathcal X. \qquad\text{(1)}
```

These statements already include exact digit words and unique arithmetic
carry paths. They are stronger than equality of counting coefficients.

## 2. Eliminate the auxiliary grammar language

Set $a=0\overline F$ and $\beta=0\overline W$. The previous grammar
has the two equations relevant here:

```math
\begin{aligned}
\mathcal X={}&W\ \sqcup\ WaMW\ \sqcup\ WaM\mathcal T aMW
                          \ \sqcup\ W0\mathcal R MMW,\\
\mathcal R={}&a\ \sqcup\ \beta\ \sqcup\ 0\mathcal R M
       \ \sqcup\ aM\mathcal T a
       \ \sqcup\ \beta M\mathcal Y\beta
       \ \sqcup\ \beta MM\mathcal T0\beta.
\end{aligned} \qquad\text{(2)}
```

Use (1) to combine the last two productions for $\mathcal R$, then
iterate its sole self-loop. Since these are least-language equations,
only a finite number $q$ of self-loop traversals is permitted:

```math
\mathcal R=\bigsqcup_{q\ge0}0^q
  \left(a\ \sqcup\ \beta\ \sqcup\ aM\mathcal T a
       \ \sqcup\ \beta M\Phi(\mathcal T)\beta\right)M^q. \qquad\text{(3)}
```

Define the single-block leaves

```math
\begin{aligned}
A_r(W)&=W0^{r+1}\overline F M^{r+1}W,\\
B_r(W)&=W0^{r+2}\overline W M^{r+2}W,
\end{aligned}\qquad r\ge0, \qquad\text{(4)}
```

and the two-source wrappers, with the shortest outer core fixed but an
arbitrary inner core $V\in\mathcal T$:

```math
\begin{aligned}
I_r(W,V)&=W0^{r+1}\overline F M V0\overline F M^{r+1}W,\\
II_r(W,V)&=W0^{r+2}\overline W M\Phi(V)0\overline W M^{r+2}W.
\end{aligned} \qquad\text{(5)}
```

Substitution of (3) into (2) yields the exact primitive decomposition

```math
\boxed{\mathcal X=\{W\}\ \sqcup\;
 \bigsqcup_{r\ge0}\{A_r(W),B_r(W)\}\ \sqcup\;
 \bigsqcup_{r\ge0}\{I_r(W,V),II_r(W,V):V\in\mathcal T\}.} \qquad\text{(6)}
```

Every old production is accounted for explicitly:

| Production in (2) or (3) | Primitive output |
| --- | --- |
| $W$ | $W$ |
| $WaMW$ | $A_0(W)$ |
| $a$ branch after $q$ loops of $\mathcal R$ | $A_{q+1}(W)$ |
| $\beta$ branch after $q$ loops | $B_q(W)$ |
| $WaM\mathcal T aMW$ | $I_0(W,V)$ |
| $aM\mathcal T a$ branch after $q$ loops | $I_{q+1}(W,V)$ |
| $\beta M\Phi(\mathcal T)\beta$ branch after $q$ loops | $II_q(W,V)$ |

Thus (6) is a consequence of exact graph elimination. It is not inferred
from finite samples or merely from the constructors preserving validity.
All four constructions in (4)-(5) preserve returning cores by their
separate universal theorems. In these three bases their phase-0 outputs
end in $p$, so they are primitive.

The widths are

```math
\begin{array}{c|c}
\text{Word}&\text{Width}\\\hline
A_r(W)&\ell+L+2r\\
B_r(W)&\ell+L+1+2r\\
I_r(W,V)&|V|+2L+2r\\
II_r(W,V)&|V|+2L+1+2r.
\end{array} \qquad\text{(7)}
```

In particular, decoding a wrapper strictly decreases the inner width.

## 3. Unique literal decoding

Disjointness and unique parameter recovery can also be seen directly,
without relying solely on the unambiguity of the original carry graph.
For all three specified sources, the first digits of $\overline F$
and $\overline W$ are nonzero and unequal. Neither $W$ nor $F$
starts with $M$, and their first digits are unequal. The source-word
audit checks these exact statements.

First normalize an arbitrary accepted core. Remove its maximal number
$q$ of outer pairs $(M,0)$. If the remaining word ends in $p$, it is
the primitive core and the exponent is $2q$. If it ends in $h$, apply
$\Phi$ and strip one outer pair $(M,0)$; the result is the primitive
core and the exponent is $2q+1$. This is the unique normal form from
Section 1. The inverse of $\Phi$ on its image is consequently

```math
\Phi^{-1}(E)=\mathrm{strip}_{M,0}(\Phi(E)), \qquad\text{(8)}
```

where exactly one outer pair is stripped. Equation (8) applies even
when $E$ itself has padding. Stripping all pairs here would lose the
phase of the inner core.

For a primitive word $U$, use the following decoder:

1. If $U=W$, stop at the base leaf.
2. Otherwise read its prefix $W$ and the maximal following zero run,
   of length $s$. The first nonzero digit selects $\overline F$ or
   $\overline W$ uniquely; verify the complete selected literal.
3. In the $\overline F$ branch, $s\ge1$. The exact word
   $W0^s\overline F M^sW$ is the leaf $A_{s-1}(W)$.
   Otherwise strip the prefix $W0^s\overline F M$ and suffix
   $0\overline F M^sW$ to recover $V$. This is $I_{s-1}(W,V)$.
4. In the $\overline W$ branch, $s\ge2$. The exact word
   $W0^s\overline W M^sW$ is the leaf $B_{s-2}(W)$.
   Otherwise strip the prefix $W0^s\overline W M$ and suffix
   $0\overline W M^sW$ to recover $E=\Phi(V)$. Apply (8) to
   recover $V$. This is $II_{s-2}(W,V)$.
5. Normalize and decode $V$ recursively.

Once $s$ and the complement literal are fixed, a leaf and a wrapper
have different lengths: the wrapper has an additional nonempty core
and a second complement literal. Thus there is no ambiguity between
the leaf and recursive alternatives. Every recovered inner core is
strictly shorter. Equations (6)-(8) prove both termination and uniqueness
for all accepted words. The implementation uses an explicit stack instead
of recursive Python calls, and also re-encodes the parsed result to reject
accidental partial matches in invalid input words.

## 4. The composition bijection

Let a code be a finite string over symbols `1` and `L`; the weights of
the symbols are respectively 1 and $L$. The empty code is allowed.
Every such string has exactly one of these decompositions, where the
displayed `L` symbols are its first and second occurrences:

```math
1^j,\qquad 1^jL1^t,\qquad 1^jL1^tL\gamma. \qquad\text{(9)}
```

Define an encoder $E$ as follows:

```math
\begin{aligned}
E(1^j)&=\Phi^j(W),\\
E(1^jL1^{2r})&=\Phi^j(A_r(W)),\\
E(1^jL1^{2r+1})&=\Phi^j(B_r(W)),\\
E(1^jL1^{2r}L\gamma)&=\Phi^j(I_r(W,E(\gamma))),\\
E(1^jL1^{2r+1}L\gamma)&=\Phi^j(II_r(W,E(\gamma))).
\end{aligned} \qquad\text{(10)}
```

Every code yields a valid core because its subcodes are shorter and
all constructors preserve validity. Conversely, normalize an accepted
core, use its unique decomposition (6), and recurse on its inner core.
Section 3 recovers exactly the parameters in (10). Thus the encoder
and decoder are mutual inverses: there is a bijection between all finite
codes and the complete language $\mathcal T$.

By (7) and the unit width increase under $\Phi$,

```math
\boxed{|E(\gamma)|=\ell+\#_1(\gamma)+L\#_L(\gamma).} \qquad\text{(11)}
```

This is a constructive explanation of the old generating function

```math
T(x)=\frac{x^\ell}{1-x-x^L}. \qquad\text{(12)}
```

For comparison, (6) alone gives

```math
X=x^\ell+\frac{x^{\ell+L}}{1-x}
           +\frac{x^{2L}T}{1-x},\qquad T=\frac{X}{1-x}.
```

Multiplication by $1-x$ and cancellation of the factor
$1-x+x^L$, whose constant coefficient is one, also yields (12).
The code proves a word-level bijection, which the generating-function
identity by itself did not establish.

Prefixing the symbol `1` is exactly $\Phi$. Prefixing `L` therefore
defines a second operation of width increase $L$, but its digit-level
implementation is recursive via (10). It is not asserted to be a fixed
literal concatenation or a finite-state transducer. This coding also does
not by itself prove that the ordinary unfolded digit language is regular.

For base 26, with $L=9$:

| Code | Word or construction | Width |
| --- | --- | ---: |
| empty | $`W=[6,14,7]`$ | 3 |
| `1` | $`F=[13,16,15,13]`$ | 4 |
| `11` | $MW0$ | 5 |
| `L` | $A_0(W)$ | 12 |
| `L1` | $B_0(W)$ | 13 |
| `LL` | $I_0(W,W)$ | 21 |
| `LL1` | $I_0(W,F)$, the earlier unary insertion I | 22 |
| `L1L` | $II_0(W,W)$, the earlier unary insertion II | 22 |
| `L11L` | $I_1(W,W)$ | 23 |
| `LL11` | $I_0(W,MW0)$ | 23 |

## 5. A failed stronger hypothesis about the earlier unary closure

Adding the two earlier unary insertions to all run-palindromic lifts
does not give the complete primitive language, even if constructors may
be applied repeatedly, to every previously produced source, and after
arbitrary source phases. The first failure in base 26 is width 23.

Here the earlier unary operations mean exactly the operations in
[universal-core-insertions.md](universal-core-insertions.md):
$`J_I(C)=I_0(C,\Phi(C))`$ and $`J_{II}(C)=II_0(C,C)`$.
Both have raw output width $`5|C|+7`$. Their inner cores are tied to the
outer source. The new two-source wrappers remove that restriction.

### 5.1 Why the bounded closure enumeration is exhaustive

Let $V$ be primitive of width $n$, and allow the source
$C=\Phi^j(V)$, of width $n+j$. Both unary insertions and every
nonempty run lift begin and end with $C$. Write $j=2q+e$ with
$`e\in\{0,1\}`$. Since
$C=M^q\Phi^e(V)0^q$, exactly $q$ outer pairs strip from the output:
the next endpoint belongs to $\mathcal X$ if $e=0$, and to
$\mathcal Y$ if $e=1$. A further inverse step in the latter case
removes one width unit. Thus primitive normalization removes exactly
$j$ digits of total width from these outputs.

A nonempty run lift has at least one block of width $2(n+j)+3$.
Its normalized output therefore has width at least

```math
3n+2j+3. \qquad\text{(13)}
```

The earlier unary insertions have normalized width

```math
5n+4j+7. \qquad\text{(14)}
```

Both strictly exceed $n$. For a bound $N$, only
$0\le j\le\lfloor(N-3n-3)/2\rfloor$ can contribute a
nontrivial operation. For each such phase the script enumerates every
palindromic symbol sequence within the remaining block-width budget,
plus both insertions when (14) is at most $N$. Processing primitive
source widths in increasing order therefore computes the full closure
inside that bound. An intermediate core beyond the bound cannot later
return below it under these operations.

There is also a useful exact phase covariance for the run lifts alone.
If $\gamma+1$ increments every extension in the run-symbol sequence,
then

```math
\mathrm{Lift}_{\gamma}(\Phi(C))
  =\Phi\bigl(\mathrm{Lift}_{\gamma+1}(C)\bigr). \qquad\text{(15)}
```

Indeed $\overline{MC0}=0\overline C M$. The phase-0 block of
$A_r$ on the shifted source is
$F0^{r+2}\overline C M^{r+2}$, the phase-2 block of $A_{r+1}$
on the original source. The phase-0 block of $B_r$ on the shifted
source is $F0^{r+2}\overline F M^{r+2}$, the phase-2 block of
$B_{r+1}$ on the original source. Their tails also agree. This proves
(15) block by block. Iteration gives the same identity with $\Phi^j$
and $\gamma+j$. Thus arbitrary source phases are redundant after
normalization for run-lift closure when all extensions are allowed.
The bounded audit still includes them explicitly. This covariance is
not applied unchanged to the old unary insertions.

### 5.2 An explicit first obstruction

Below width 23, the nontrivial primitive outputs start at width 12.
A width-12 or larger source cannot produce another nontrivial primitive
before width 39 by (13). Hence only the shortest source $W$ and its
phases can contribute at width 23.

The old unary insertions have normalized widths $22+4j$, never 23.
By (15), any run lift of a source phase normalizes to a run lift of
$W$ with adjusted extensions. Its block budget is $23-3=20$.
There is one symbol of each width at least 9. A palindromic symbol
sequence of total width 20 can therefore only be one block of width
20 or two equal blocks of width 10. These give $B_5(W)$, code
`L11111111111`, and the repeated $B_0$ block, code `L1L1`.

The complete language has four primitive cores at width 23. The other
two, excluded by the preceding argument, are

```text
code L11L:
[6,14,7,0,0,12,9,10,12,25,6,14,7,0,12,9,10,12,25,25,6,14,7]

code LL11:
[6,14,7,0,12,9,10,12,25,25,6,14,7,0,0,12,9,10,12,25,6,14,7]
```

All smaller primitive cores are generated: apart from $W$, below width
21 only the single-block leaves occur; width 21 also has `LL`, the repeated $A_0$
block; width 22 additionally has the two old unary insertions `LL1`
and `L1L`. Thus 23 is the first missing width, not merely the first
failure found in an incomplete enumeration.

The complete bounded audit through width 40 produces 88 primitive
cores, out of 531 in the full language. Its artifact saves each produced
word and a constructor derivation. The two missing width-23 words are
provided explicitly by the new wrappers. This preserves the failed
unary-completeness hypothesis as a useful restriction, rather than
silently replacing it with the successful two-source construction.

## 6. Executable artifacts and independent checks

- [Reusable codec](../lychrelf/shared_core_codec.py): literal encoder,
  decoder, and complete four-phase construction for the three bases.
- [Codec certificate](../scripts/certify_shared_core_codec.py) and
  [saved result](../results/shared_core_codec.json): compare composition
  outputs with the complete literal grammar, record width counts,
  literal-set hashes, and nested examples.
- [Independent validator](../scripts/validate_shared_core_codec.py) and
  [saved validation](../results/shared_core_codec_validation.json):
  enumerate words directly from the complete source automata and verify
  all four half-steps with integer arithmetic, independently of the
  codec's digit-column arithmetic.
- [Older unary-closure audit](../scripts/audit_unary_core_closure.py) and
  [saved derivations](../results/unary_core_closure.json).
- [Focused tests](../tests/test_shared_core_codec.py): complete small
  literal-language comparison, independent numeric return, malformed
  words, damaged inner literals, incorrect padding, and the first unary
  obstruction.

| Base | Exhaustive word-audit maximum width | Complete graph words checked |
| ---: | ---: | ---: |
| 26 | 40 | 3020 |
| 1010 | 86 | 908 |
| 1106 | 71 | 677 |

The independent audit checks 4605 complete graph words and 18,576
integer half-steps, including 39 separately saved examples. Those
examples include the code of 40 `L` symbols (20 wrapper levels) in every
base. It also verifies
4605 instances of $E(1\gamma)=\Phi(E(\gamma))$. Source files and
prior certificates are bound by SHA256 hashes.

Reproduce from the repository root:

```sh
python3 scripts/certify_shared_core_codec.py
python3 scripts/validate_shared_core_codec.py
python3 scripts/audit_unary_core_closure.py
python3 -m unittest discover -s tests -p 'test_shared_core_codec.py'
```

The all-width theorem is the chain of exact implications in Sections
1-4; the finite computations audit its transcription and implementation.
No additional base scan is used. This work provides a complete structural
description inside three known returning-core languages and a reusable
constructor for further structural research; it does not resolve the
decimal Lychrel problem.
