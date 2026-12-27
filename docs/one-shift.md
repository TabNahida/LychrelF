# The first possible palindrome after a one-step shift

**English** · [简体中文](one-shift.zh-CN.md) · [Topic index](topics.md)

Fix $b\ge3$. Add a positive integer to its ordinary digit reversal in base $b$. Suppose the first sum appends a zero, so $T_b(x)=bx$. **The earliest possible palindrome is at step $r+1$**, where $2^r\le b<2^{r+1}$. This holds with either convention about checking the initial value. Every such start is nonpalindromic.

The entire orbit up to this sharp bound has a closed formula.

```math
T_b^{j+1}(x)=\bigl(1+(b-1)2^j\bigr)x,\qquad 0\le j\le r .
```

In decimal the first four multipliers are 10, 19, 37 and 73. The smallest start illustrates the equality case.

```math
1089\longrightarrow10890\longrightarrow20691\longrightarrow40293
\longrightarrow79497 .
```

## Which inputs attain the bound?

Write $x=(b^2-1)C$. The expansion of $C$ in base $b$ is a palindrome using only 0 and 1. Every maximal run, including both end runs, has length at least two. All such words work. This is the known 1089 graph case of reverse multiples with multiplier $b-1$. See [Sloane, *2178 and All That*, section 3](https://arxiv.org/pdf/1307.0453) and [Kendrick, *Young Graphs*, Theorem 3.1](https://arxiv.org/pdf/1410.0106). We use this representation to study the **later additions**.

The first possible time is attained **exactly** by the following run lengths in $C$.

| Base | Runs of ones | Internal runs of zeros | Attaining starts of width 200 |
|---|---|---|---:|
| $b=2^r$ | 2 or 3 | at least 3 | 316,736,660,954,425 |
| $b=2^{r+1}-1$ | 2 | at least 2 | 22,823,908,391,878 |
| All others | 2 | at least 3 | 316,816,790,665 |

In particular $C=(11)_b$ works in every base, giving the four digits $[1,0,b-2,b-1]$. At 200 digits all three rows start with the same pool of 218,922,995,834,555,169,026 one-step solutions. For $b=10$ the last row counts those with first palindrome at step four.

## A local proof

Let $D$ count the digits of $x$. Read the $D-2$ digits of $C$ from the low end, indexed from 3 through $D$. Pad by three zeros at each end to obtain $c_0,\ldots,c_{D+3}$. For a parameter $1\le t\le b$ use the following symmetric row of raw coefficients, allowing values above $b-1$.

```math
w_i(t)=(t-1)(c_i+c_{i+3})+(b-t)(c_{i+1}+c_{i+2}),
\qquad 0\le i\le D .
```

Multiplying by $b^i$ and adding gives $(1+(b-1)t)x$. When $2t\le b$, the actual digit is $z_i=w_i(t)+c_i-bc_{i+1}$. Checking the ten four-bit windows without a singleton in either inner position gives $0\le z_i<b$. The carries telescope, and the two end digits are $t$ and $t-1$. Thus this term is not a palindrome. Its next sum has raw coefficients

```math
z_i+z_{D-i}=w_i(2t).
```

Starting at $t=1$ proves the multiplier formula by doubling. At $t=2^r$ the row has positive ends less than the base and all coefficients are at most $2b-2$. A palindrome now occurs if and only if no carry is needed. Indeed, a final overflow forces leading digit 1 and units digit $b-1$. Without overflow, matching end digits forces both adjacent carries to vanish. Repeat inward.

The window `1111` always overflows. The windows `1110` and `0111` fit only for $t=b$. The window `1001` fits only for $2t=b+1$, and `0110` fits in every case at this time. The other windows impose no further condition. This gives the three rows of the table.

## Counting by width

Represent a run of ones of length $k+2$ by a packet of length $k+4$ in the original number. A zero run of length $h+2$ becomes a gap of length $h$. The generating polynomial for a packet is $P(z)=z^4$, with an extra $z^5$ for a power of two. Gaps have series $G(z)=z/(1-z)$, replaced by $1/(1-z)$ in a Mersenne base. The center is either one packet or a gap between two identical packets. Each further symmetric layer adds two equal gaps and two equal packets. The series by input width is

```math
\frac{P(z)+P(z^2)G(z)}{1-P(z^2)G(z^2)} .
```

The [Lean proof](../formal/OneSharp.lean) includes necessity, sharpness and uniqueness of the mask. The [counting code](../scripts/one_shift.py) evaluates the series separately. Continue to the [exact lifetime of the multiplier formula](shift-duration.md) and [verification instructions](pal-shift.md).
