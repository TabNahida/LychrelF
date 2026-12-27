# How many consecutive terms can be palindromes?

**English** · [简体中文](pal-chains.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** The decimal maximum is **four**, attained by precisely the positive palindromes made of zeros and ones. For example, `101 → 202 → 404 → 808 → 1616`. The maximum in base seven is **eight**. These are bounds on consecutive terms of an orbit continued through palindromes. A later return is allowed.

## The exact maximum in every base

Take $2^r<b\le2^{r+1}$. In an odd base factor $b+1=2^{v+1}u$ with $u$ odd. The length includes the first palindrome. Every maximizing input in the last column is a palindrome. The restriction on neighboring nonzero digits applies to both odd-base rows.

| Base | Maximum | Least start | All maximizing starts |
|---|---:|---:|---|
| Even $b$ | $r+1$ | $1$ | Digits 0 or 1 |
| Odd $b$, $u>1$ | $r+v+2$ | $u$ | Digits 0 or $u$, no adjacent nonzeros |
| $b=2^{v+1}-1$ | $3v+2$ | $1$ | Digits 0 or 1, no adjacent nonzeros |

For instance, in base 11 the least start is 3. The six successive palindromes are `3, 6, 11, 22, 44, 88` in that base. In base 7 the eight are `1, 2, 4, 11, 22, 44, 121, 242`. The value $242_7$ doubles to $514_7$.

These maxima can also occur starting at step one of a nonpalindromic input. Let $a$ be the least start from the table. The word `a000` goes to `a00a`. This distinguishes a first hit at a positive step from a palindrome already present at step zero.

## Why a third change of width is impossible

A palindrome doubles under reverse-and-add. The [column criterion](pal-landings.md) has just two possibilities. With no growth every digit doubles separately. To grow and stay palindromic, every nonzero digit has to equal $(b+1)/2$. Thus growth requires odd $b$. In binary the last bit of a double is zero, so the consecutive maximum is one. See [sampling every other term](pal-spacing.md) for a nontrivial binary bound.

Without growth, $r$ doublings are possible exactly for words of zeros and ones. Suppose the first growth follows $j$ ordinary doublings. For every initial nonzero digit $a$ one has $2^{j+1}a=b+1$. Hence $j\le v$, with equality exactly when $a=u$.

Write $C$ for the pattern of nonzero digits read as a base-$b$ integer with digits 0 and 1. The new value is $(b+1)C$, whose digits are adjacent sums of the bits of $C$ with zeros beyond the ends. Its outer digits are 1. Its largest digit is 1 exactly when the original pattern has no adjacent ones, and 2 otherwise.

If $u>1$ a second growth is impossible, since a power of two cannot equal $(b+1)/2$. The final $r$ doublings require a pattern without adjacent ones. If $u=1$, then $r=v$. A second growth requires exactly $v$ intervening doublings, again requiring no adjacent ones in $C$. Immediately after the first growth the outer two digits at each end are nonzero. Thus after the second growth there is a digit 2 as well as the leading 1, and every digit is at most 2. Exactly $v-1$ further doublings are possible. No later doubling can put all nonzero digits at a single common value.

## Checks and counts

At width $d$ in any even base there are $2^{\lfloor(d-1)/2\rfloor}$ maximizing starts. In odd bases count [sparse binary palindromes](pal-spacing.md) of that width and replace each 1 by $u$. At 200 digits this gives **218,922,995,834,555,169,026** in every odd base.

The [two kernels](../results/pal_chains_lean.json) verify [the split at the first growth](../formal/PalSplit.lean), the [even and odd bounds](../formal/PalLengths.lean), the [Mersenne case](../formal/PalMersenne.lean), equality conditions and witnesses. Independently, [C++](../scripts/pal_chains.cpp) checks **408,012,546** positive inputs across bases 2 through 128. [Python](../scripts/pal_chains.py) compares the [observed counts](../results/pal_chains.txt) with the formulas. In each `W` row the first two numbers are base and width. Four [landing counts](pal-landings.md) follow, then pairs of chain length and number of starting palindromes.

```sh
xmake -b pal_chains
python3 scripts/pal_chains.py --search --lean
```
