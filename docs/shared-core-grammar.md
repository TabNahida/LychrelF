# One literal-word grammar behind three complete core languages

**English** · [简体中文](shared-core-grammar.zh-CN.md) · [Topic index](topics.md)

The complete exact returning-core languages in bases 26, 1010, and 1106
share more than their previously proved counting formula. After
compressing deterministic paths, their useful carry graphs are the same
seven-junction labeled graph. Four path labels are determined by a
shortest core $W$, its first raw core image $F$, and their digitwise
complements. Substitution into one four-language grammar therefore
constructs **every** accepted core in each of these three bases.

This explains the common denominator
$1-x-x^{2\ell+3}$ structurally. It also gives a unique representative
under core stepping and outer padding. The fixed-source palindromic
mixtures of all run-extended universal blocks remain a strict subset:
the first missing representative widths are 22, 82, and 67 respectively.

All completeness claims refer to the exact two-core-map architecture in
[the complete graph certificate](shared-core-language.md). No all-base
classification, ordinary numerical-orbit separation, or mathematical
novelty is asserted.

## 1. Words, maps, and the three source cores

Words are most significant digit first and retain their stated widths.
Let $M=b-1$, let $\overline C$ complement every digit to $M$, and let
$\Phi$ denote the partial raw core map

```math
Z=w+bR_n(w)+b-1-b^n,\qquad
\Phi(w)=Z+R_{n+1}(Z)+1,
```

with both intermediate width tests. An accepted width-$`n`$ core satisfies
$\Phi^2(C)=MC0$. Let $\mathcal T$ be the complete language of such
cores in one of the three specified bases.

Use the following shortest word $W$ and put $F=\Phi(W)$:

| Base | $\ell=\lvert W\rvert$ | $W$, using decimal digit values | Last digit $p$ | Last digit $h$ of $F$ |
| ---: | ---: | --- | ---: | ---: |
| 26 | 3 | `[6,14,7]` | 7 | 13 |
| 1010 | 15 | `[253,62,898,384,448,851,82,771,82,850,448,384,899,62,253]` | 253 | 505 |
| 1106 | 12 | `[276,70,708,73,545,907,907,545,73,707,69,277]` | 277 | 553 |

Here $p=(b+2)/4$ and $h=b/2$, and $`|F|=\ell+1`$. The complete
literal $F$ words are saved in the
[new grammar certificate](../results/shared_core_grammar.json).
Neither palindromicity of $W$ nor equality of its two endpoint digits
is needed. In particular, the displayed longer words are not palindromes.

Define the auxiliary literals

```math
a=0\overline F,\qquad \beta=0\overline W. \qquad\text{(1)}
```

Their widths are $\ell+2$ and $\ell+1$ respectively. These are word
constants; the auxiliary language $\mathcal R$ below is not a core
language.

## 2. The exact seven-junction graph

The complete useful graphs have the following sizes:

| Base | Useful states | Useful ordinary edges | Junctions | Compressed paths |
| ---: | ---: | ---: | ---: | ---: |
| 26 | 18 | 24 | 7 | 13 |
| 1010 | 66 | 72 | 7 | 13 |
| 1106 | 54 | 60 | 7 | 13 |

The seven junction roles are $`P,X_0,Y_0,D,U,R,E`$. The first three
are the useful initial states, with already-emitted final low digits
$0,p,h$. There are nine single-edge paths:

| From | To | Emitted high digit | Emitted low digit |
| --- | --- | ---: | ---: |
| $D$ | $P$ | $M$ | 0 |
| $D$ | $Y_0$ | $M$ | $h$ |
| $P$ | $P$ | $M$ | 0 |
| $P$ | $X_0$ | $M$ | $p$ |
| $P$ | $Y_0$ | $M$ | $h$ |
| $R$ | $R$ | 0 | $M$ |
| $R$ | $U$ | 0 | $h-1$ |
| $E$ | $U$ | 0 | $h-1$ |
| $E$ | $R$ | 0 | $M$ |

None terminates at a center. The other four paths have deterministic
interiors. Write $C^-$ for the word obtained by deleting the final digit
of $C$. A path entry $(L,R_0)$ means that continuing through the entire
path sends an inner language $K$ to $LKR_0$; the right word already
reverses the order of emitted low digits.

| From | To | Path length | Left word $L$ | Right word $R_0$ | Unique terminal word encountered along this path |
| --- | --- | ---: | --- | --- | --- |
| $X_0$ | $E$ | $\ell$ | $W$ | $MW^-$ | $W^-$ |
| $Y_0$ | $R$ | $\ell+1$ | $F$ | $MF^-$ | $F^-$ |
| $U$ | $P$ | $\ell+1$ | $\overline F$ | $0\overline F^-$ | $\overline F^-$ |
| $R$ | $D$ | $\ell+1$ | $\beta$ | $\beta$ | $\beta$ |

The terminal may be an odd state or an even edge, depending on the
word length. The actual terminal word, not just its parity or count,
is checked. This handles the even minimum width in base 1106 without
an assumption copied from the odd-width examples.

Every useful vertex is either one of these seven junctions or lies
in exactly one path interior. Every useful ordinary edge occurs once
in the path table. There are no other accepting states or accepting
edges. The stored artifact includes every full state index, every
individual edge, and the terminal reconstruction along each path.
The useful initial states are exactly the three already listed.

The interior-vertex count is
$(\ell-1)+3\ell=4\ell-1$, giving $4\ell+6$ useful states.
The edge count is $9+\ell+3(\ell+1)=4\ell+12$. The compressed graph
is strongly connected. Its eight simple weighted cycles have lengths
1 twice, $2\ell+3$ twice, and $2\ell+4$ four times. These describe
the graph topology, not distinct numerical reverse-and-add mechanisms.

## 3. A complete four-language grammar

Define $`\mathcal X=K_{X_0}p`$, $`\mathcal Y=K_{Y_0}h`$, and
$\mathcal R=K_R$. The exact language equations are

```math
\boxed{\begin{aligned}
\mathcal T={}&\mathcal X\ \cup\ \mathcal Y\ \cup\ M\mathcal T0,\\
\mathcal Y={}&F\ \cup\ F\mathcal R MF,\\
\mathcal X={}&W\ \cup\ WaMW\ \cup\ WaM\mathcal T aMW
                    \ \cup\ W0\mathcal R MMW,\\
\mathcal R={}&a\ \cup\ \beta\ \cup\ 0\mathcal R M
             \ \cup\ aM\mathcal T a
             \ \cup\ \beta M\mathcal Y\beta
             \ \cup\ \beta MM\mathcal T0\beta.
\end{aligned}} \qquad\text{(2)}
```

They are least fixed-point equations: start from literal productions
and use finitely many recursive productions. Every recursive wrapping
adds positive length, so they enumerate the language in increasing width.

Here is the elimination explicitly. The three outgoing edges at $P$
give $K_P=M\mathcal T$. At $D$,

```math
K_D=MK_P0\ \cup\ M\mathcal Y
     =MM\mathcal T0\ \cup\ M\mathcal Y.
```

The long $U$ path gives

```math
0K_U(h-1)=a\ \cup\ aK_Pa=a\ \cup\ aM\mathcal T a.
```

Thus the two outgoing edges at $E$ imply

```math
K_E=a\ \cup\ aM\mathcal T a\ \cup\ 0\mathcal R M.
```

The $X_0$ and $Y_0$ long paths give, after restoring their final low
digits,

```math
\mathcal X=W\ \cup\ WK_E MW,\qquad
\mathcal Y=F\ \cup\ F\mathcal R MF.
```

Finally, the three outgoing paths at $R$ give

```math
\mathcal R=0K_U(h-1)\ \cup\ 0\mathcal R M
                       \ \cup\ \beta\ \cup\ \beta K_D\beta.
```

Substituting the preceding formulas yields every term of (2).
This is exact elimination of a completely covered graph, so it proves
both inclusions at arbitrary word length. A bounded comparison of word
sets is an additional transcription audit, not the completeness proof.

The original digit equations give unique arithmetic carries for each
accepted word. Hence accepting graph paths, and their compressed
derivations from $\mathcal T$, are unambiguous. The folded pair-label
language is regular; (2) is an unfolded linear context-free grammar.
No ordinary digit-language regularity follows merely from its counting
function.

## 4. Structural derivation of the shared denominator

Use $T,X,Y,R$ for length generating functions of the four languages,
and put $L=2\ell+3$. From (2),

```math
\begin{aligned}
(1-x^2)T&=X+Y,\\
Y&=x^{\ell+1}+x^L R,\\
X&=x^\ell+x^{\ell+L}+x^{2L}T+x^L R,\\
R&=x^{\ell+1}+x^{\ell+2}+x^2R+2x^{L+2}T+x^L Y.
\end{aligned} \qquad\text{(3)}
```

Let $D=1-x^2-x^{2L}$ and $A=x^\ell(1+x+x^L)$. Eliminate
$X,Y$ to obtain

```math
DT=A+2x^L R,\qquad DR=xA+2x^{L+2}T.
```

Subtract $x$ times the first equation from the second:

```math
(D+2x^{L+1})(R-xT)=0.
```

The first factor has constant coefficient one and is invertible in
formal power series. Therefore $R=xT$, and

```math
T=\frac{x^\ell(1+x+x^L)}{1-x^2-2x^{L+1}-x^{2L}}
 =\frac{x^\ell}{1-x-x^L}. \qquad\text{(4)}
```

The other three series are

```math
R=xT,\qquad X=(1-x)T=x^\ell+x^LT,\qquad Y=xX. \qquad\text{(5)}
```

Thus the denominator is explained by the shared labeled graph and its
lengths, without guessing it from initial coefficients. Equation (4)
agrees with the earlier independent per-state polynomial certificates.
Although $X=x^\ell+x^LT$ counts as if there were one extra operation
of width $L$, this series identity alone does not define a literal-word
operation. The actual construction is (2).

## 5. Unique representatives under padding and core stepping

Every word in $\mathcal X$ ends with $p$, every word in $\mathcal Y$
ends with $h$, and the third production of $\mathcal T$ ends with
zero. These digits are distinct. Therefore every accepted core has the
unique padding decomposition

```math
M^jV0^j,\qquad j\ge0,\quad V\in\mathcal X\cup\mathcal Y. \qquad\text{(6)}
```

Removing padding changes the counting series to
$(1-x^2)T=(1+x)X$. No accepted word begins with zero, because its
first digit is the first digit of $W$, the first digit of $F$, or $M$.

The existing exact padding identity gives

```math
\Phi(MC0)=M\Phi(C)0,
```

with the domains preserved. If $C$ returns, applying this identity to
$\Phi^2(C)=MC0$ shows that $\Phi(C)$ returns too. The map is injective
on returning words of a fixed width: equal images imply equal second
images, hence equal padded original words.

For $C\in\mathcal X$, its useful initial carry state has
$`c_L=1,c_R=0,d_L=0`$. Its first intermediate $Z$ consequently has
low and high digits both $p-1$. The first raw image has last digit

```math
f_0=(p-1)+(p-1)+1=2p-1=h.
```

Thus $\Phi(\mathcal X)\subseteq\mathcal Y$. Equation (5) gives
$`|\mathcal Y_{n+1}|=|\mathcal X_n|`$ at every width. Injectivity and
these finite per-width cardinalities prove that
$\Phi:\mathcal X\to\mathcal Y$ is a bijection. Moreover,
$\Phi^2(\mathcal X)=M\mathcal X0$.

Combining this with (6), every accepted core has a unique representation

```math
\boxed{C=\Phi^j(V),\qquad j\ge0,\quad V\in\mathcal X.} \qquad\text{(7)}
```

This is a normal form for the core-step and padding relation. It is
different from the earlier primitive-root theorem for lift B alone.
The number of representatives at width $n$ is
$`c_n-c_{n-1}=[n=\ell]+c_{n-L}`$.

There is a direct reduction algorithm. Strip all outer $(M,0)$ pairs,
leaving $U\in\mathcal X\cup\mathcal Y$. If $U$ ends in $p$, it is
the representative. If it ends in $h$, compute $\Phi(U)$ and strip
its one outer $(M,0)$ pair to obtain the unique $V\in\mathcal X$.
If $k$ pairs were stripped initially, the exponent in (7) is $2k$ in
the first case and $2k+1$ in the second. This classifies the stated
core relation, not intersections of full ordinary integer trajectories.

## 6. Run-extended lifts remain a strict sublanguage

Fix the original source chain beginning at $W$. The run-extended
blocks for its $W$ phase are

```math
A_m=W0^{m+1}\overline F M^{m+1},\qquad
B_m=W0^{m+2}\overline W M^{m+2},\qquad m\ge0.
```

Their widths are $L+2m$ and $L+1+2m$. Thus there is exactly one
symbol of every width $d\ge L$. Any palindrome of these full symbols,
followed by $W$, is an accepted core by the
[universal run-lift theorem](run-core-lifts.md). It ends in $p$, so
it belongs to $\mathcal X$.

This symbol encoding is injective in the three current bases. After
the common initial $W$, the zero-run length is recovered exactly:
the first digits of both $\overline W$ and $\overline F$ are nonzero.
Those two first digits differ, so they determine A or B when a run
length admits both. The middle word and final maximum run then determine
the whole block. Distinct blocks are not prefixes of each other. At the
end, the remaining suffix $W$ is recognized by its length. These digit
conditions are checked in the certificate, rather than assumed for
arbitrary returning cores.

Let $S(x)=x^L/(1-x)$ count the block alphabet by width. The generating
function for palindromic symbol words is

```math
P(x)=\frac{1+S(x)}{1-S(x^2)}.
```

The numerator permits an empty center or one central block; each outer
matching pair contributes $S(x^2)$. Therefore this fixed-source
sublanguage has series

```math
x^\ell P(x)
=x^\ell\frac{(1+x)(1-x+x^L)}{1-x^2-x^{2L}}. \qquad\text{(8)}
```

Compare it with $X=(1-x)x^\ell/(1-x-x^L)$. The coefficients agree
through width $\ell+2L$. At width $\ell+2L+1=5\ell+7$,
the full primitive count is three, while (8) gives one. Indeed, the
primitive series is $x^\ell(1+x^L/(1-x-x^L))$: at offset $2L+1$
the remaining factor contributes the coefficient of $x^{L+1}$. This
counts either $L+1$ unit steps, or one step of width $L$ and one unit
step in either order. A symbol palindrome at that offset
can only be a single block; a matching pair has even total width and
three blocks already require at least $3L$.

The sole fixed-source run-palindrome word at that width is

```math
W0^{\ell+3}\overline F M^{\ell+3}W.
```

The other two primitive words have uniform formulas:

```math
\boxed{WaMF aMW,\qquad W0\beta MF\beta MMW.} \qquad\text{(9)}
```

The first uses the $WaM\mathcal T aMW$ production with
$\mathcal T\ni F$. The second uses $W0\mathcal R MMW$ with
$\mathcal R\ni\beta M\mathcal Y\beta$ and $\mathcal Y\ni F$.
They fail fixed-source block decoding immediately after an initial
A or B block: the following prefix begins with $F$, whose first digit
differs from the first digit of $W$.

| Base | First strict-subset width | Full primitive count | Fixed-source run-palindrome count |
| ---: | ---: | ---: | ---: |
| 26 | 22 | 3 | 1 |
| 1010 | 82 | 3 | 1 |
| 1106 | 67 | 3 | 1 |

Thus even allowing every internal run length does not make those
fixed-source palindromic lifts exhaustive. This rejects a natural
stronger hypothesis. It does not classify every possible iteration of
lifts on changing source cores, or transformations interleaved with
core steps.

## 7. A finite structural criterion and its limits

The useful criterion is exact coverage by Section 2: three specified
initial states; seven junctions; the nine short edges; the four labeled
deterministic paths with their terminal words; and no omitted useful
states, edges, or centers. Whenever a complete exact core automaton
satisfies these conditions, the same elimination proves (2), and the
same algebra proves (4). The digit and initial-carry conditions in
Section 5 then establish its normal form.

Topology alone without terminal positions and path lengths is
insufficient for the count formula. The actual-word grammar additionally
requires the labels. Finding this arrangement as a subgraph is an
existence construction, not a completeness certificate: other useful
branches could add cores.

The known complete graphs in bases 50 and 1286 do not satisfy this
criterion. Their minimum width is seven, for which this graph would
have 34 useful states. They actually have 174 and 184. Their previously
recorded count discrepancies therefore have a concrete structural
counterpart. Nothing here extrapolates the three successful graphs to
every accepting base.

## 8. Reproduction and independent checks

```sh
python3 scripts/certify_shared_core_grammar.py
python3 scripts/validate_shared_core_grammar.py
python3 -m unittest discover -s tests -p 'test_shared_core_grammar.py' -v
```

The [generator](../scripts/certify_shared_core_grammar.py) checks exact
coverage and all literal path and terminal identities against the
previously completed, independently validated source graphs. It does
not rescan new bases or truncate the useful graphs by width. The full
source graph archive and its existing independent closure report are
bound by SHA256.

The [independent validator](../scripts/validate_shared_core_grammar.py)
reconstructs all outgoing transitions of all 138 useful states using
the 256-carry column solver: 510 outgoing edges, including transitions
to nonuseful states. It also checks the 39 compressed paths, their
terminal words, and their full useful-edge coverage. Complete source
closure was independently checked in the preceding graph report;
this new audit does not describe its useful-state recheck as another
full reachable-graph reconstruction.

Four focused tests retain the valid base-26 skeleton and reject a
changed literal digit with unchanged topology, a removed accepting
center, and a duplicated path. Thus a graph with the right outline but
incorrect labels, terminal data, or path multiplicity is not accepted.

Independent graph and four-language enumerators agree on every word
through widths 26, 86, and 71 in bases 26, 1010, and 1106. All 1785
resulting words satisfy the original integer core equations, all width
conditions, and the representative reduction in Section 5. The checks
also compare the image of each enumerated $\mathcal X$ slice with the
next $\mathcal Y$ slice, and audit the strict-sublanguage counts and
both explicit missing words in (9).

An independent conceptual review checked that the normal-form
surjectivity uses the all-width identity $Y=xX$ from the unambiguous
grammar, together with the padding commutation and preservation of
$\mathcal T$. It does not infer surjectivity from the bounded audit.

The [result](../results/shared_core_grammar.json) and
[validation record](../results/shared_core_grammar_validation.json)
retain source hashes, paths, literals, count arrays, and obstruction
witnesses. Finite arithmetic checks audit implementation; arbitrary
length and uniqueness follow from the complete graph reduction and
the proofs above.
