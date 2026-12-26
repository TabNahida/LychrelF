# All-index exclusion for the unresolved base-27026 self-loop

**English** · [简体中文](base27026-self-loop.zh-CN.md) · [Topic index](topics.md)

## 1. Result and scope

The remaining `00001100` self-loop on the shortest base-27026 carry
path cannot accept after any positive number of inserted traversals.
The same conclusion covers its padded copy in the frozen width-fifteen
catalogue. This resolves two of that report's fifteen unresolved
templates, without changing the frozen report or its validation.

The earlier [carry-pumping reduction](width15-carry-pumping.md),
independently [reviewed here](width15-carry-pumping-review.md), gives
the necessary integer-center condition

```math
C_n\in\{-1,-2305\},
```

where

```math
C_{n+3}=-3C_{n+2}+12C_{n+1}+64C_n,\qquad
(C_0,C_1,C_2)=(-1,-39593,81327).\qquad\text{(1)}
```

Here n counts the inserted self-loop traversals. The center residual
is `(C_n b + D_n)/(16384*4^n)`. We prove both target equations completely:

```math
C_n=-1\iff n=0,\qquad C_n\ne-2305\quad(n\ge0).\qquad\text{(2)}
```

In fact the first statement follows from the stronger exact valuation

```math
\boxed{v_3(C_n+1)=v_3(n)\quad\text{for every integer }n>0.}\qquad\text{(3)}
```

No finite search cutoff is used in (2) or (3). The conclusion applies
to this fixed insertion point, fixed loop, and retained suffix. It
does not classify arbitrary mixtures of carry cycles or provide a new
ordinary Lychrel family.

## 2. A complete nine-state orbit excludes the second target

Put `s_n=(C_n,C_(n+1),C_(n+2))^T`. Then `s_(n+1)=T s_n`, with

```math
T=\begin{pmatrix}0&1&0\\0&0&1\\64&12&-3\end{pmatrix}.
```

Modulo 19, the complete orbit of the initial state is

```text
(18, 3, 7), (3, 7, 8), (7, 8, 5),
(8, 5,16), (5,16,11), (16,11,4),
(11,4, 4), (4, 4,18), (4,18,3),
then (18,3,7) again.
```

The first coordinates are `18,3,7,8,5,16,11,4,4`. None equals 13,
whereas `-2305 = 13 mod 19`. The closing equality is an equality of
the entire recurrence state, so determinism proves this exclusion for
all nonnegative n. It is not an inference from nine observed terms.

## 3. A matrix binomial lifting lemma

Let p be an odd prime, B an integer square matrix, v an integer column,
and ell an integer row. Suppose `ell B v` is a unit modulo p. Then for
every integer m > 0,

```math
v_p\!\left(\ell((I+pB)^m-I)v\right)=1+v_p(m).\qquad\text{(4)}
```

Indeed the matrix binomial theorem, valid because I commutes with B,
gives

```math
\ell((I+pB)^m-I)v
=pm\,\ell Bv+
\sum_{k=2}^{m}p^k\binom mk\ell B^kv.
```

The first term has valuation exactly `1+v_p(m)`. For a term with
`2 <= k <= m`, use the exact identity
`k*binom(m,k)=m*binom(m-1,k-1)`. It yields

```math
v_p\!\left(p^k\binom mk\ell B^kv\right)
\ge v_p(m)+k-v_p(k)\ge v_p(m)+2.
```

The last inequality holds for every k >= 2 and odd p: if `a=v_p(k)`,
then either a=0 or `k>=3^a>=a+2`. A zero term has infinite valuation
and causes no exception. Thus higher terms cannot cancel the first
term at its lowest power of p, proving (4). The empty higher sum for
m=1 is also covered.

This general lemma requires a unit projected first derivative. Merely
knowing `T^h=I mod p` would not be enough.

## 4. Application at the prime three

Modulo three, T is the cyclic permutation matrix of order three.
The initial state reduces to `(2,1,0)`, so

```math
C_n+1\not\equiv0\pmod3\quad\text{if }3\nmid n.\qquad\text{(5)}
```

Direct integer multiplication gives the exact identity

```math
T^3=I+3B,\qquad
B=\begin{pmatrix}
21&4&-1\\-64&9&7\\448&20&-12
\end{pmatrix}.\qquad\text{(6)}
```

For `ell=(1,0,0)` and `v=(-1,-39593,81327)^T`,

```math
\ell Bv=21(-1)+4(-39593)-81327=-239720\equiv1\pmod3.\qquad\text{(7)}
```

If `n=3m>0`, then

```math
C_n+1=\ell(T^{3m}-I)v=\ell((I+3B)^m-I)v.
```

The lifting lemma gives
`v_3(C_n+1)=1+v_3(m)=v_3(n)`. For `3` not dividing n, (5) gives
the same equality with both sides zero. This proves (3) for every
positive n. In particular its valuation is finite, whereas a zero
`C_n+1` would have infinite valuation. Therefore `C_n=-1` has exactly
the already known solution n=0.

## 5. Consequence for the two saved templates

The frozen necessary target reduction uses the conic identity,
`149` exclusion, 5-adic argument, and `C_n=7 mod 8`; this note does
not replace those dependencies with a finite sample. Combined with
(2), it proves that no positive insertion has even an integer center
base, before imposing the other digit and carry conditions.

The two applicable template records have source rows 131 and 142,
insertion depths one and two, and algebra certificate 17. Both have
the identical symbolic insertion state

```text
p=(b-2)/16, t=(5b-2)/8, carries=00001100
```

and the identical retained suffix

```text
01001001,11010010,10110001,00110111,00111111
```

Their parity is odd. The earlier leading padding therefore changes
neither the numerator recurrence nor this exclusion. At n=0 the
retained original path accepts in base 27026. For this contribution
alone, the old 15 unresolved templates reduce to 13; other concurrent
research is not included in that count.

## 6. Discovery attempts and finite controls

An initial 2-adic guess, `v_2(C_n+1)=v_2(n)+3`, agreed with the first
seven positive terms but failed at n=8: `C_8+1=-747767168` has valuation
seven, while the guessed formula gives six. That proposed formula was
discarded. Its failure does not exclude a different 2-adic approach.

A modular discovery scan considered odd primes below 1000, with a
maximum of one million recurrence-state transitions per prime. The
prime 19 supplied the short closed orbit above. The theorem requires
only its explicitly saved nine states, not the breadth of that scan.

The 3-adic identity is also checked directly through n=1002 as a
bounded transcription control. Those 1002 checks are not its proof;
the integer matrix identity, unit condition, and binomial lemma are
the all-index argument. No actual reverse-and-add seed trajectory is
extended, and no earlier source-bound artifact is rewritten.

## 7. Reproduction

```bash
python3 scripts/probe_base27026_self_loop.py
python3 scripts/validate_base27026_self_loop.py
```

The producer saves the exact matrices, closed modular states, projected
unit, applicable template identities, and finite-control limits. The
independent validator imports no producer arithmetic, checks the full
matrix congruence entry by entry, closes the modular orbit, rechecks the
target-reduction dependency and both template states, and reproduces
the finite controls. All new reports bind their sources by SHA-256.
