# Four binary palindromes two additions apart

**English** · [简体中文](pal-spacing.zh-CN.md) · [Topic index](topics.md)

A positive binary palindrome cannot stay palindromic for the very next term, since doubling appends a zero. If we sample every **two** additions, the longest possible string of palindromes has length **four**. Starting from 1 gives `1, 3, 9, 27` in decimal at times 0, 2, 4, 6. At time 8 the value is 81. The orbit returns to palindromes at times 10 and 12.

At 200 bits there are **355,578,467,742** starts attaining the bound. This counts actual starts and includes time zero. The result puts no upper bound on the total number of palindrome visits.

## A two-word test

Start with a positive binary palindrome $x$. Say that a word has a conflict when two 1s have positions differing by exactly three. Check the following conditions.

1. $x$ has no adjacent 1s, or every run in $x$ has length at least two, including the zero runs.
2. $x$ has no conflict.
3. $3x$ has no conflict.

The first condition is equivalent to a palindrome at time 2. The first two are equivalent to palindromes at times 2 and 4. All three are equivalent to palindromes at times 2, 4 and 6. In code the no-conflict check is `(x & (x >> 3)) == 0`.

## Why the fifth is impossible

For palindromic $x$ the first two iterates are $2x,3x$. Write $X(z)$ for the bit polynomial of $x$, with the least significant bit at degree zero. A return to a palindrome forces the bit polynomial of $3x$ to be one of

```math
A(z)X(z),\quad B(z)X(z),\qquad A(z)=1+z,\quad B(z)=1-z+z^2.
```

Both multipliers evaluate to 3 at $z=2$. With no carry, adjacent sums give $A$. With one more bit of growth, compare the two columns producing the same output digit. For input bits $a_i$ of $x$ extended by zeros, put $q_i=a_{i-1}+a_i$. Let $c_i$ be the carry entering column $i$ of the sum producing $3x$, and $u_i$ the carry leaving its opposite column. Start with $u_0=1,c_1=0$.

Assume $u_i=a_i$ and $c_{i+1}=a_{i-1}$. Equating the high output at column $i$ to the low output at column $i+1$ gives $2c_{i+2}+u_{i+1}=2a_i+a_{i+1}$. Both sides encode a pair of bits, proving the induction. The output coefficient is therefore $a_i-a_{i-1}+a_{i-2}$. The coefficients of $B X$ are legal precisely when neither `010` nor `101` occurs, testing also the zero padding. Conversely, either legal product gives a palindrome by symmetry.

The second bit from the right flips each time, forcing $A$ and $B$ to alternate. Their product is $1+z^3$. Thus the next return is possible precisely when the original word has no conflict. Repeat one position later for $3x$. A fifth palindrome would require $(1+z^3)^2 X(z)$ to have only binary coefficients. Its degree-three coefficient is at least two.

## Counting by runs

The table describes every starting palindrome attaining **at least** the indicated number of visits. Use the same row for all its one runs and intervening zero runs. A single one run needs no gap.

| Visits | First factor | Lengths of runs of 1s | Lengths of runs of 0s |
|---:|---|---|---|
| 2 | $A$ | $1$ | $\ge1$ |
| 2 | $B$ | $\ge2$ | $\ge2$ |
| 3 | $A$ | $1$ | $1,\ \ge3$ |
| 3 | $B$ | $2,3$ | $\ge3$ |
| 4 | $A$ | $1$ | $\ge4$ |
| 4 | $B$ | $3$ | $3,\ \ge5$ |

For three visits the first conflict rule excludes a zero run of length two and a one run of length at least four. To reach four, $A$ makes each 1 into `11`, requiring original gaps of at least four. In the $B$ case, `11` becomes `1001`, which has a conflict, and `111` becomes `10101`. Each gap loses two zeros, so original gaps of four are forbidden too.

For a fixed row, let $P(z),G(z)$ sum the monomials for the allowed lengths of one and zero runs, respectively. The middle is a one run or a zero run between two equal one runs. Each new outer layer adds a pair of equal zero runs and a pair of equal one runs. Thus the generating function by bit length is

```math
\frac{P(z)+P(z^2)G(z)}{1-P(z^2)G(z^2)}.
```

[Lean and Nanoda](../results/pal_spacing_lean.json) verify the [criterion](../formal/PalApart.lean) and [sharp bound](../formal/PalFour.lean) at every width. The [independent enumeration](../scripts/pal_chains.cpp) checks all **805,306,366** binary palindrome starts through 57 bits. The `S` rows in the [table](../results/pal_chains.txt) give width, then counts in pairs by second bit, zero first, at thresholds 1 through 4. [Coefficients and checks](../results/pal_chains.json) agree. See [reproduction](pal-chains.md).
