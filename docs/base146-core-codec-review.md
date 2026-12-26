# Independent conceptual review of the base-146 three-symbol codec

**English** · [简体中文](base146-core-codec-review.zh-CN.md) · [Topic index](topics.md)

## 1. Conclusion and scope

No mathematical defect was found in the grammar elimination, unique
codec, or finite-seed obstruction in
[the codec proof](base146-core-codec.md). The reviewed implementation
matches those constructions. This review does not turn the finite
checks into all-width proofs: the all-width conclusions rely on the
literal arguments detailed below and on the previously certified complete
carry grammar and phase-domain identities.

The old-operation counting comparison uses the fixed shortest source.
The stronger theorem allowing arbitrary finite seed sets, outer phases,
and inner sources is a separate conclusion of the border and prefix
argument. The review checked this distinction explicitly; the finite
counting gap is not used as its proof.

## 2. Elimination checked against all eighteen literal paths

Let $`J_D,J_P,J_X,J_Q,J_U,J_Y,J_R,J_E`$ have exactly the meanings in the
complete eight-junction grammar. Direct substitution of its four P
paths gives $J_P=M\mathcal T$. The D paths give
$`J_D=M(J_P0\sqcup J_Y73)=M\Phi(\mathcal T)`$, using the previously
proved endpoint normal form. The X and Q paths, after restoring the
initial low digit 37, are respectively

```math
J_X37=\{W\}\sqcup WJ_EMW,
\qquad J_Q37=AM\mathcal T0B.
```

The U paths, with low digit 72 restored, give

```math
J_U72=\{\overline F\}\sqcup
\overline F M\mathcal T0\overline F\sqcup BJ_EMA.
```

The two E paths are $0J_U72$ and $0J_RM$. Substitution yields exactly
the four E alternatives in the codec proof. The R paths consist of
those same two terms, its asymmetric self-loop, its beta terminal, and
$\beta J_D\beta$. Replacing the shared terms by E and replacing $J_D$
by its expression above yields exactly the four R alternatives.

The Y-to-D path has not disappeared unnoticed. With its final digit 73
restored, it equals $\overline B J_D0\overline A$, which is precisely
$\Phi(\mathcal K(C))$ as C ranges over $\mathcal T$. It is included in
the main image branch. The complete grammar's other extra paths survive
as the auxiliary K rules. Thus no accepting production is omitted by
the elimination.

The use of the arithmetic image $\Phi(\mathcal T)$ is justified by the
prior complete-language endpoint and normal-form proof, including domain
equivalence for padding. It is not inferred from equality of counting
series. Every substituted recursive child is shorter, except R-to-E,
so the subsequent finite parsing induction also rules out a larger
unreachable solution of the displayed set equations.

## 3. Unique parsing and implementation

The branch distinctions are literal and exhaustive inside each exact
language:

- T image words end in 73 or zero. The other T branches end in 37.
  Their initial pairs distinguish K from the terminal and L.
- E branches start with `(0,0)`, `(0,72)`, or the alpha prefix. The
  alpha terminal has a shorter fixed width than every E L output.
- R E-words start with `(0,0)`, `(0,72)`, or `(0,73)`. The R K branch
  starts with `(0,109,63)`. The beta terminal and R L branch start with
  `(0,109,135)` and are separated by their widths.

The only non-literal inverse is the main image branch or the inner image
in R L. Applying $\Phi$, removing exactly one $(M,0)$ pair, and checking
the forward image recovers its unique returning predecessor. The decoder
uses that operation, never treats a partial prefix match as sufficient,
and checks the final re-encoding.

The sole width-preserving transition R-to-E cannot form a zero-width
cycle: every E nonterminal continuation decreases width. Ordering E
before R at equal width supplies the stated termination measure. The
encoder's explicit frame stack correctly accounts for this transition
without introducing an arithmetic image. It adds the image frame in the
R L branch, where that arithmetic operation is required.

The three widths are 5, 7, and 6 plus the code weight, respectively.
In particular, the R-to-E step contributes weight one despite preserving
the word, and R L contributes weight 13 including its inner raw image.
Those details are consistent in both algorithms and the counting law.

## 4. Arbitrary-phase finite-seed obstruction

The literal family is

```math
H_m=W(0B)^m\alpha(MA)^mMW,\qquad m\ge1.
```

Its initial pair `(36,10)` occurs only at the first and last copies of
W. The 36 digits in A are followed by 82; all other blocks have no 36.
A border of length one fails because the endpoints are 36 and 37. Any
longer proper border must therefore start at the final W and have width
five. W is indeed a border. Thus W is the only nonempty proper border
of every $H_m$, not merely the only border in the sampled range.

The normalized-border lemma then forces the primitive outer source of
any old constructor producing $H_m$ to be W. Write its actual outer
source as $C=\Phi^j(W)$. The reviewed normalized prefixes are

```math
W0^{j+r+1}\overline F\quad\text{for run A / wrapper I},
```

```math
W0^{j+r+2}\overline W\quad\text{for run B / wrapper II}.
```

For clarity, the phase arithmetic giving these exponents is:

- If $j=2q$, then $C=M^qW0^q$ and $\Phi(C)=M^qF0^q$.
  Removing q outer padding pairs contributes q zeros after W; the
  complemented source contributes another q. The exponents are
  $2q+r+1$ and $2q+r+2$.
- If $j=2q+1$, use the constructor's phase-2 word and
  $\Phi(C)=M^{q+1}W0^{q+1}$. Removing $q+1$ pairs leaves
  $q+1$ zeros after W. The complementary source contributes q zeros
  for run A / wrapper I and $q+1$ for run B / wrapper II. The totals
  are $2q+r+2=j+r+1$ and $2q+r+3=j+r+2$.

The inner wrapper source does not enter either prefix. A nonempty
palindromic run mixture has the prefix of its first block, regardless of
the rest of the mixture. Hence these arguments cover the advertised
arbitrary inner sources, all nonnegative phases, and permitted mixtures.

After the first zero run these prefixes have digit 73 or 109. Every
$H_m$ instead starts with $W,0,72$, so no old constructor can first
create this primitive root. A K output is itself primitive and starts
with `(36,82)`, so K cannot first create it either. Phase shifts and
exact padding preserve primitive roots.

Consequently an $H_m$ root in the stated operation closure must be the
root of a supplied seed. Their distinct widths $18+14m$ force infinitely
many required seed roots. The argument applies to the forward old
constructors plus K and the explicitly allowed phase/padding operations;
it does not introduce inverse wrappers, arbitrary substring extraction,
or other unlisted operations.

## 5. Read-only and additional finite checks

The review reran the certificate checks without invoking any frozen
artifact writer:

- Original graph: 588 states, 600 edges, eight junctions, all 18 literal
  paths, all 48 useful vertices and 58 useful edges.
- Direct original-graph word sets through width 50: 7,308 T words,
  5,124 E words, and 6,104 R words; 29,280 integer half-steps.
- The smaller fixed-source operation closure again has its first gap
  at width 32, with LK the sole missing word.

Additional targeted checks verified 400 normalized constructor prefixes:
outer phases 0 through 9, extensions 0 through 3, both A/B first blocks,
single and mixed three-block palindromes, both wrappers, and inner codes
empty, K, and LK. Each had the predicted literal prefix and border W.
Twenty-four directly constructed $H_m$ words, with $1\le m\le24$, were
independently checked for exact return and sole proper border width five.

The [review script](../scripts/review_base146_core_codec.py) and
[review record](../results/base146_core_codec_review.json) preserve these
parameters, individual targeted rows, and source hashes. The all-width
claims remain the proofs in Sections 2--4, not extrapolations of those
checks. No changes to the frozen codec branch were needed.
