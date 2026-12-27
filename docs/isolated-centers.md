# Seventy fixed digits force eight increases

**English** · [简体中文](isolated-centers.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** For any $b=2^L-1$ with $L\ge5$, fix the 35 digits at each end of [the input $X(C)$](scale-digits.md). The center $C$ may be any word, including the empty word. All these inputs share the same first and last 27 digits at each time $0\le t\le8L+1$, regardless of width. They all gain a digit at $jL+1$ for $1\le j\le8$ and nowhere else in this window. Only $2L$ can be a palindrome time.

This gives **$b^{D-70}$ inputs at every width $D\ge70$**. In bases 63 through 2047 of this form, the [exact upper bounds](mersenne-streaks.md) show that the streak is as long as possible. In larger bases this construction is a lower bound.

## 1. How far can a carry travel?

Take out the outer 27 digits on each side. The remaining block $Z=0^8C0^8$ has width $m+16$ with $m=|C|$. Reverse it at its full assigned width, preserving leading zeros. Let $R(Z)$ denote that reversal and $S=Z+R(Z)$. When $S$ fits, write it in the same width and prepend one zero if the exterior gains a digit. Let $e$ equal 1 on an increase and 0 otherwise.

Before carrying, the column sums are symmetric. In the reversed valuation, replacing $b$ units by one at the next higher original position can only decrease the total. Thus the reversed value after carrying is at most $S$. The extra zero multiplies that reversal by $b^e$. The [column inequality](../formal/ScaleMass.lean) gives

```math
S_{t+1}\le(1+b^e)S_t,\qquad S_0<2b^{m+8}.
```

After $t$ steps let $g$ be the number of increases so far. The present width is $m+16+g$. To make the **next** addition fit for $0\le t\le8L$ it suffices to show

```math
2\cdot 2^t(b+1)^g\le 2^g b^{8+g}.
```

When $g<2$, we have $t\le2L$, so the left side is at most $2(b+1)^3\le b^8$. Otherwise $2^t\le(b+1)^8$ and $(1+1/b)^{8+g}\le(32/31)^{16}<2$. This proves the inequality by induction over the [assigned schedule](../formal/ScaleBound.lean). Now the [independent exterior](../formal/ScaleFamily.lean) forces exactly that schedule on the ordinary integer.

Eight zeros per side are sharp for **this independent-block test** uniformly over the bases. In base 16383 take $C=[16382]$. With seven zeros per side the initial width is 15. After 111 additions and seven increases it is 22. Addition 112 needs 23 digits, one step before the eighth scheduled increase. The [integer check](../scripts/scale_digits.py) reproduces this counterexample.

## 2. More starting integers with the same first image

The first eleven opposite sums from the outside are the following.

```math
1,0,2b-4,2b-8,2b-2,20,2b-26,11,2b-13,24,2b-30 .
```

Keep the leading 1 and final zero. Each other sum $q$ can be split independently in $\min(q+1,2b-1-q)$ ordered ways. Changing these splits preserves the first image, as well as non-palindromicity and the outer sum at time zero. The product gives at least the following many distinct starts of width $D$ with eight tight gaps.

```math
3\cdot7\cdot21\cdot25\cdot12\cdot12\cdot25\cdot29\cdot b^{D-70}
=1\,151\,010\,000\,b^{D-70}.
```

For fixed $b$ this is a positive fraction of **all** inputs at each width. The [typical delay theorem](typical-delay.md) therefore implies that the fraction of these starts hitting a palindrome by $8L+1$ tends to zero as $D$ increases. This conclusion concerns a sequence of populations of integers. It leaves the infinite future of each particular orbit open.
