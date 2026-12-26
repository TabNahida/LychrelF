# A complete three-symbol literal codec in base 146

**English** · [简体中文](base146-core-codec.zh-CN.md) · [Topic index](topics.md)

Every exact returning core in base 146 has one and only one finite code
over the symbols **1, L, K**, with respective width increments **1, 13,
14**. The empty code represents the shortest core of width 5. The
construction uses two auxiliary word languages and gives actual inverse
encoder and decoder algorithms.

The result is a literal bijection proved by elimination of the complete
carry grammar and unique parsing. The known counting series alone would
not establish it. A tempting simpler extension fails: adding the fixed
context K to all the older run lifts and wrappers still misses a
32-digit core. In fact, even arbitrary finitely many source cores do not
make that smaller operation system complete.

This classifies the exact two-core-map returning language in base 146.
A compatible exterior shell is still required to turn an internal word
into an ordinary Lychrel integer. See the
[explicit shell consequence](base146-context-shell-families.md).
No mathematical novelty or decimal Lychrel claim is made.

## 1. Constants and the complete graph being transformed

All digit words are most significant first and retain their stated widths.
Put $M=145$, and complement digits by $\overline d=145-d$. The constants
are

~~~text
W = [36,10,92,9,37]
F = [72,92,59,58,91,73] = Phi(W)
A = [36,82,112,49,55,72]
B = [72,55,50,111,81,37]
~~~

Define

```math
\alpha=0\overline F,\qquad \beta=0\overline W,\qquad
  \mathcal K(C)=AM C0B. \qquad\text{(1)}
```

Here $`|W|=5`$, $`|F|=|A|=|B|=6`$, $`|\alpha|=7`$, and $`|\beta|=6`$.
The raw core map is

```math
Z=C+bR_n(C)+b-1-b^n,\qquad
  \Phi(C)=Z+R_{n+1}(Z)+1,\qquad b=146. \qquad\text{(2)}
```

Both stages must fit width $n+1$. Let $\mathcal T$ denote the complete
language satisfying $\Phi^2(C)=MC0$ with valid domains throughout.

The [previous complete grammar](core-constructor-obstructions.md)
has eight junctions and eighteen literal paths, covering all 48 useful
states and 58 useful edges of the complete 588-state reachable graph.
Write $`J_D,J_P,J_X,J_Q,J_U,J_Y,J_R,J_E`$ for its eight inner-word
languages. In this note the two essential auxiliary languages are

```math
\mathcal E=J_E,\qquad \mathcal R=J_R. \qquad\text{(3)}
```

Their words need not themselves be returning cores.

Every accepted core has the unique normal form $\Phi^j(V)$, where $V$
ends in 37 and is primitive. The complete language has endpoint classes
37, 73, and zero, with

```math
37\longmapsto73\longmapsto0,\qquad0\longmapsto0.
```

Consequently

```math
\Phi(\mathcal T)=J_P0\ \sqcup\ J_Y73. \qquad\text{(4)}
```

This follows from the previously proved endpoint normal form and padding
commutation, including its domain equivalence. In particular, the image
language is the complement of the primitive branch inside $\mathcal T$.

## 2. Eliminating five junction languages

The four paths out of $P$ give $J_P=M\mathcal T$. The two paths out of
$D$, together with (4), give $J_D=M\Phi(\mathcal T)$. Appending the
initial low digit 37 to the $X$ and $Q$ branches gives

```math
\begin{aligned}
J_X37&=\{W\}\ \sqcup\ W\mathcal E MW,\\
J_Q37&=AM\mathcal T0B=\mathcal K(\mathcal T).
\end{aligned}
\qquad\text{(5)}
```

The three $U$ alternatives, after appending digit 72, are

```math
J_U72=
 \{\overline F\}\ \sqcup\;
 \overline F M\mathcal T0\overline F\ \sqcup\;
 B\mathcal E MA. \qquad\text{(6)}
```

Here $\overline F$ ends in 72 and $A$ ends in 72, which restores the
last digits omitted by the original path literals.

The two paths out of $E$ are $0J_U72$ and $0J_RM$. The original $R$
alternatives contain those same two terms, plus the asymmetric loop
and two beta branches. Substituting (4)--(6) gives the exact equations

```math
\boxed{\begin{aligned}
\mathcal T={}&\{W\}\ \sqcup\ \Phi(\mathcal T)\;
 \sqcup\ W\mathcal E MW\ \sqcup\ AM\mathcal T0B,\\
\mathcal E={}&\{\alpha\}\ \sqcup\ 0\mathcal RM\;
 \sqcup\ \alpha M\mathcal T\alpha\;
 \sqcup\ 0B\mathcal E MA,\\
\mathcal R={}&\{\beta\}\ \sqcup\ \mathcal E\;
 \sqcup\ \beta M\Phi(\mathcal T)\beta\;
 \sqcup\ 0\overline A\mathcal R M\overline B .
\end{aligned}} \qquad\text{(7)}
```

These are least-language equations, using finitely many productions before
a terminal. No accepting branch is dropped. The three additional paths
relative to the older seven-junction grammar have distinct roles:

| Original extra path | Its role in (7) |
| --- | --- |
| $U\to E$ | $0B\mathcal E MA$ |
| $R\to R$ with the asymmetric literals | $0\overline A\mathcal R M\overline B$ |
| $Y\to D$ | the shifted image of $\mathcal K(\mathcal T)$ |

For the last row, the fixed-context phase certificate yields the exact
identity

```math
\Phi(\mathcal K(C))
   =\overline B M\Phi(C)0\overline A. \qquad\text{(8)}
```

The original $Y\to D$ path, with its final digit 73 restored, gives
$\overline B J_D0\overline A$, equal to (8) by
$J_D=M\Phi(\mathcal T)$. Thus using the arithmetic image branch in (7)
does not overlook the extra $Y$ path.

The other two extra paths act on auxiliary languages. Replacing them
only by another application of $\mathcal K$ to a returning core would
lose their literal positions. Section 6 gives the resulting obstruction.

## 3. The three mutually recursive encoders

Let $\epsilon$ be the empty code and $\gamma$ an arbitrary suffix.
Define $T(\gamma),E(\gamma),R(\gamma)$ by the following table.

| Initial symbol | $T$ encoder | $E$ encoder | $R$ encoder |
| --- | --- | --- | --- |
| empty | $W$ | $\alpha$ | $\beta$ |
| $1\gamma$ | $\Phi(T(\gamma))$ | $0R(\gamma)M$ | $E(\gamma)$ |
| $L\gamma$ | $WE(\gamma)MW$ | $\alpha MT(\gamma)\alpha$ | $\beta M\Phi(T(\gamma))\beta$ |
| $K\gamma$ | $AMT(\gamma)0B$ | $0BE(\gamma)MA$ | $0\overline A R(\gamma)M\overline B$ |

Every recursive call consumes one symbol, so these rules define words
for every finite code. Their least images satisfy exactly (7).
The $T$ encoder therefore constructs valid returning cores; the $E,R$
encoders construct their respective exact auxiliary languages.

The implementation uses an explicit frame stack. The $R(1\gamma)$
rule has no surrounding literal to save, while $R(L\gamma)$ saves a
single raw image operation around its eventual returning-core child.
This avoids recursive Python calls even for long codes.

Prefixing 1 to a main-language code is exactly $\Phi$. Prefixing K
is exactly the fixed context $\mathcal K$. Prefixing L is a new
well-defined operation on returning cores, implemented through the
auxiliary encoders; it is not asserted to be a fixed literal context
on the input core itself.

## 4. Why decoding is unique and terminates

Each nonterminal's alternatives are disjoint for direct literal reasons.

For $\mathcal T$, the image branch ends in 73 or zero. All primitive
alternatives end in 37. The K branch starts with $(36,82)$, while the
L branch and the terminal $W$ start with $(36,10)$. The terminal has
width 5; a main L output has width at least 18.

For $\mathcal E$, the 1 branch starts with $(0,0)$ and the K branch
with $(0,72)$. The terminal and L branch start with
$\alpha=(0,73,53,86,87,54,72)$; their widths distinguish the terminal.
The L branch has the exact prefix $\alpha M$ and suffix $\alpha$.

For $\mathcal R$, the 1 branch is an E word and starts with
$(0,0)$, $(0,72)$, or $(0,73)$. The K branch starts with
$(0,109,63)$, while the terminal and L branch start with
$\beta=(0,109,135,53,136,108)$. Again the terminal has its fixed
short length; the L branch has prefix $\beta M$ and suffix $\beta$.

The image branches have a unique inverse. On the image of the returning
language,

```math
\Phi^{-1}(C)=\mathrm{strip}_{M,0}(\Phi(C)), \qquad\text{(9)}
```

where exactly one pair is removed. This follows from
$\Phi^2(C)=MC0$ and injectivity. It is used both in the main 1 branch
and inside the R L branch. Applying (9) to an arbitrary input additionally
requires checking the displayed padding and the forward image equality.

A main decoder can combine consecutive 1 steps: strip maximal outer
$(M,0)$ pairs, accounting for two symbols each; if the remaining word
ends in 73, apply (9) once, accounting for one further symbol. The result
is the unique primitive root.

Every other branch strips the exact displayed prefix and suffix. All
such recursive calls decrease the remaining word width, except
$R(1\gamma)\to E(\gamma)$, which preserves width. That sole exception
changes state from R to E, whose next nonterminal rule decreases width.
Thus width together with the order E before R gives a terminating
parsing measure. A final re-encoding check rejects invalid words that
merely match a partial literal prefix.

Induction on this measure proves that every word in (7) decodes to one
code, and induction on code length proves that encoding followed by
decoding returns the original code. This proves the all-width bijections

```math
\{1,L,K\}^*\ \longleftrightarrow\ \mathcal T,\quad
  \{1,L,K\}^*\ \longleftrightarrow\ \mathcal E,\quad
  \{1,L,K\}^*\ \longleftrightarrow\ \mathcal R. \qquad\text{(10)}
```

## 5. Weights and the literal explanation of the generating function

Let $`w(\gamma)=\#_1(\gamma)+13\#_L(\gamma)+14\#_K(\gamma)`$.
Every row of the encoder table gives

```math
|T(\gamma)|=5+w(\gamma),\qquad
  |E(\gamma)|=7+w(\gamma),\qquad
  |R(\gamma)|=6+w(\gamma). \qquad\text{(11)}
```

For the less immediate rules,
$`|R(1\gamma)|=|E(\gamma)|=6+1+w(\gamma)`$ and
$`|\beta M\Phi(T(\gamma))\beta|=6+13+w(\gamma)`$.
The main L rule has length $5+(7+w)+1+5=5+13+w$.
The two asymmetric auxiliary contexts each add 14 digits.

All finite strings with positive symbol weights have counting series
$1/(1-x-x^{13}-x^{14})$. The literal bijections therefore prove

```math
T(x)=\frac{x^5}{1-x-x^{13}-x^{14}},\quad
  E(x)=\frac{x^7}{1-x-x^{13}-x^{14}},\quad
  R(x)=\frac{x^6}{1-x-x^{13}-x^{14}}. \qquad\text{(12)}
```

The first series agrees with the earlier independent polynomial
certificate. Equation (12) is now a consequence of a constructive
word-level bijection. Neither the rational count nor the codec asserts
that the ordinary unfolded digit language is regular.

Examples:

| Code | Interpretation | Width |
| --- | --- | ---: |
| empty | $W$ | 5 |
| 1 | $F$ | 6 |
| L | first old run leaf | 18 |
| K | $\mathcal K(W)$ | 19 |
| LL | first old wrapper around $W$ | 31 |
| LK | first missing word in the K-only extension | 32 |
| KL | $\mathcal K$ applied to the first old run leaf | 32 |
| L1K | an asymmetric operation in the R auxiliary language | 33 |

## 6. Failed hypothesis: ordinary K plus the old constructors

A natural attempt retains the old fixed-source run leaves and both
wrappers, allows arbitrary returning inner cores, and adds $\Phi$ and
$\mathcal K$. In the code table this allows K in state T but disallows
K in E or R. Without an auxiliary K, the alternating E/R unit steps
and their L termination reproduce exactly the earlier leaf/wrapper
decoder.

A K in an auxiliary state first requires an L of weight 13 to enter
that state, then a K of weight 14. Thus all words below width
$5+13+14=32$ are already covered by the smaller construction.
At width 32, it misses exactly the code LK: the complete language has
35 words, while this smaller closure has 34. The missing word is

~~~text
[36,10,92,9,37,0,72,55,50,111,81,37,0,73,53,86,
 87,54,72,145,36,82,112,49,55,72,145,36,10,92,9,37]
~~~

Its generalization is

```math
H_m=T(LK^m)=W(0B)^m\alpha(MA)^mMW,\qquad m\ge1,
\qquad |H_m|=18+14m. \qquad\text{(13)}
```

These words are valid returning cores by the complete grammar.
The first pair $(36,10)$ occurs only at the beginning and at the final
copy of $W$: the only other 36 digits occur in copies of $A$ and are
followed by 82. Therefore the only nonempty proper border is exactly
$W$, of length 5. Each word is primitive because it ends in 37.

This also rules out generation by the old constructors with **arbitrary
outer sources and arbitrary phases**, even after adding K. By the
previous normalized-border lemma, a nontrivial old output has its outer
source's primitive root as a proper border. To produce $H_m$, that root
would therefore have to be $W$.

Write such an outer source as $\Phi^j(W)$. Substitution into the four
constructor phase formulas gives the following normalized prefixes:

| First old block / wrapper | Prefix after primitive normalization |
| --- | --- |
| Run A or wrapper I | $W0^{j+r+1}\overline F$ |
| Run B or wrapper II | $W0^{j+r+2}\overline W$ |

Here $r\ge0$ is the old extension parameter. For even $j=2q$, strip
$q$ outer padding pairs directly. For odd $j=2q+1$, use phase 2 and
strip $q+1$ pairs; the displayed exponents follow in both cases.
A palindromic mixture has the same prefix dictated by its first block.

After the first zero run, these prefixes begin with 73 or 109.
Every $H_m$ instead begins with $W,0,72$. Hence no old constructor
can first create its primitive root. A K output begins with $(36,82)$,
so K cannot create that root either. Phase shifts and exact padding
normalization leave roots unchanged.

Consequently each $H_m$ must already be a root of a supplied seed if it
appears in the closure of the old operations plus K. The distinct widths
in (13) give infinitely many such roots. **No finite seed set completes
that smaller operation system.** The complete codec avoids this
obstruction through the two auxiliary K productions in (7), rather than
by adding more seed examples.

## 7. Reproducible evidence and scope

The new implementation and audit are:

- [Codec library](../lychrelf/base146_core_codec.py).
- [Generator](../scripts/certify_base146_core_codec.py) and
  [saved certificate](../results/base146_core_codec.json).
- [Independent validator](../scripts/validate_base146_core_codec.py) and
  [saved validation](../results/base146_core_codec_validation.json).
- [Focused tests](../tests/test_base146_core_codec.py).

The validator first reconstructs all 588 original states and 600 edges
using the independent carry oracle, and rechecks all eighteen compressed
paths. It then enumerates inner words directly from the original graph,
independently of the codec's three-language recurrence.

Through width 50, it compares all 7,308 T words, 5,124 E words, and
6,104 R words with their codes, literal re-encodings, distinctness,
weights, and saved set hashes. For returning words it checks all four
integer half-steps and the effects of prefixing 1 and K. Twelve nested
and boundary examples bring the integer half-step audit to 29,280.

A separate bounded construction directly applies old leaves, wrappers,
integer core images, and K. It reproduces the first 32-digit gap and
its exact missing word without filtering the codec's codes. Ten
instances of (13) are checked for their sole proper border and raw
return. The infinite obstruction follows from the literal prefix and
border argument, rather than these samples.

~~~sh
python3 scripts/certify_base146_core_codec.py
python3 scripts/validate_base146_core_codec.py
python3 -m unittest discover -s tests -p 'test_base146_core_codec.py'
~~~

All earlier sources, proof documents, and certificates remain unchanged.
The new certificate binds their relevant hashes. The all-width claim is
the exact elimination and inverse parsing proof in Sections 2--4;
bounded enumeration audits its implementation and transcription.
