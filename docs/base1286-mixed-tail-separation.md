# Pairwise separation and counting of the base-1286 mixed core families

**English** · [简体中文](base1286-mixed-tail-separation.zh-CN.md) · [Topic index](topics.md)

The [universal mixed-block construction](universal-core-lifts.md) gives
one returning core for every palindrome in the symbols A and B. In base
1286, all these families have pairwise different exact polynomial tails,
even when positive parameter rescaling and phase rotation are allowed.
This strengthens comparison with the original seven-digit family alone.
It does not assert disjointness of individual numerical trajectories,
minimality, or mathematical novelty.

## 1. Equality of the even-phase invariant

Fix $b=1286$. For a core of value $w$ and width $\ell$, the common
outer shell has even-phase polynomial

```math
\mathcal A q^2+\mathcal Bq+\mathcal C,
\qquad
\mathcal A=(u+1)b^\ell c,\quad
\mathcal B=(w-b^\ell)c,\quad \mathcal C=v>0,
```

where $u,v,c$ are the same fixed outer-shell constants for every core.
The ratio $\mathcal B^2/\mathcal A$ is unchanged by any positive
rescaling $q\mapsto\lambda q$. After canceling the common positive
factor $c/(u+1)$, this ratio is

```math
J(w,\ell)=\frac{(b^\ell-w)^2}{b^\ell}. \qquad\text{(1)}
```

Suppose two valid fixed-width words have equal $J$, and write their
widths as $\ell$ and $\ell+d$, with $d\ge0$. Their positive deficits
$`\delta_1=b^\ell-w_1`$ and $`\delta_2=b^{\ell+d}-w_2`$ satisfy

```math
\frac{\delta_2}{\delta_1}=b^{d/2}. \qquad\text{(2)}
```

Since 1286 has exactly one factor of two, it is not a rational square.
The left side is rational, so $d$ must be even. Put $d=2t$. Equation
(2) gives

```math
w_2=b^{\ell+2t}-b^{\ell+t}+b^tw_1.
```

In words, this is exactly

```math
W_2=(b-1)^tW_10^t. \qquad\text{(3)}
```

Thus equality of $J$ means equality of the words when their widths
agree, or precisely maximum/zero shell padding when the widths differ.
This conclusion applies to every pair of valid fixed-width core words
in this nonsquare base.

## 2. Apply the criterion to both even phases

Let $W_s$ denote a mixed core indexed by a block-symbol palindrome $s$,
and let $F_s$ be its first core-map image. The explicit phase formulas
in the universal-lift theorem show:

- every $W_s$ begins and ends with digit 322;
- every $F_s$ begins and ends with digit 643.

Neither type begins with 1285 or ends with zero. Therefore (3) is
impossible for a positive width difference. At equal width, equality
of $J$ forces equality of the digit words. A word $W_s$ cannot equal
any $F_t$, because their first digits differ.

The $W$ blocks are prefix-free: both start with the original $W0$,
but the next digits for A and B are respectively 642 and 0. The $F$
blocks are prefix-free too: both start with the original $F0$, but
their next digits are respectively 963 and 642. The fixed terminal
words have widths seven and eight. Reading blocks until that fixed
tail remains uniquely recovers $s$ in both phases. Consequently
different symbol palindromes produce different $W$ words and different
$F$ words.

It follows that all values

```math
\{J(W_s),J(F_s):s\text{ is a block-symbol palindrome}\}
```

are pairwise distinct. The odd phases have constant polynomial
coefficient $`\mathrm{val}(Q)-b^{1204}<0`$, while the even phases
have the positive constant $v$. A positive rescaling cannot change
this sign. Thus, in any proposed phase-rotated equality between two
full tails, the initial even phase must match an even phase. The
invariant excludes such a match for distinct symbol palindromes.

The conclusion also survives any whole-cycle parameter advance, which
is another positive rescaling. It compares exact polynomial families;
it does not rule out isolated intersections between numerical orbits.

## 3. Exact width generating functions

The two core blocks have widths 17 and 18. A symbol palindrome consists
of an empty, A, or B center, enclosed by any sequence of matching outer
symbol pairs. If $P(x)$ counts these palindromes by expanded block width,
then

```math
P(x)=1+x^{17}+x^{18}+(x^{34}+x^{36})P(x).
```

Prefix-free encoding makes this a count of distinct core words, and
Section 2 makes it a count of pairwise inequivalent exact tails. Adding
the fixed seven-digit core tail gives

```math
\boxed{C(x)=\frac{x^7(1+x^{17}+x^{18})}{1-x^{34}-x^{36}}.} \qquad\text{(4)}
```

For the shell at $k=1$, the fixed outer words and two single-digit
runs add 2409 digits. Its corresponding seed-width generating function
is therefore $x^{2409}C(x)$. These generating functions count this
explicit constructed subset, not every base-1286 Lychrel number or
every inequivalent core family.

## 4. Finite arithmetic audit

The [checker](../scripts/check_base1286_tail_separation.py) expands all
45 symbol palindromes of length at most seven. All 90 even-phase
invariants are different. The exact core counts through width 133 agree
with (4); eight symbols already require at least 143 core digits, so
the finite comparison covers every coefficient in that range. The
[result record](../results/base1286_mixed_tail_separation.json) retains
the symbol words and the counts. This is an arithmetic audit of the
formulas, separate from the unrestricted proof above.

```bash
python3 scripts/check_base1286_tail_separation.py
```
