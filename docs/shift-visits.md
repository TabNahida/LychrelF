# Palindromes on the way to a one-digit shift

**English** · [简体中文](shift-visits.zh-CN.md) · [Topic index](topics.md)

Fix a base $b$ and add a positive integer to its unpadded digit reversal at every step. Suppose $x$ is **not a palindrome** and $T_b^p(x)=bx$. Which intermediate terms can be palindromes? A single visit rules out a Lychrel number under either convention.

**In bases 2 through 1,000,000, exactly 65 bases admit a visit.** Each has a single possible delay $p$ for such a visit. There are 73 triples $(b,p,i)$ with a palindrome at time $i$ and 69 different $(b,p,S)$ with $S$ the **entire nonempty set** of intermediate palindrome times. The [two range scans](visit-search.md) cover every width. The [data](../results/shift_visits.json) give a shortest input and a complete width test for each exact set.

| Delay $p$ | Bases |
|---:|---|
| 3 | 12, 17, 29, 225, 380, 844, 1100, 6353, 15128, 61713 |
| 4 | 40, 67, 81, 3481, 7441, 12256, 126496, 933121 |
| 5 | 144, 263, 884, 6945, 96194, 125985, 229184, 252961 |
| 6 | 78, 106, 109, 388, 544, 1039, 1380, 2983, 10477, 15625, 18474, 25219, 41833, 60481, 241578, 522118 |
| 7 | 214, 257, 1547, 2112, 4127, 503937 |
| 8 | 8320, 16447, 263938, 795414 |
| 9 | 1826, 9053, 33024, 35624, 65663 |
| 10 | 10987, 73840, 81054, 131584, 191674, 262399 |
| 11 | 525312 |
| 12 | 803011 |

Of the 73 triples, 60 visit at the first step. In base 78 the only possible time is the penultimate step. Its shortest witness gives these words at times 0, 5 and 6. Each entry is a digit written in decimal.

```math
\begin{aligned}
x&=[1,0,0,69,41,40,68,1],\\
T_{78}^5(x)&=[39,0,34,59,59,34,0,39],\\
T_{78}^6(x)&=[1,0,0,69,41,40,68,1,0].
\end{aligned}
```

## Why specifying all the times matters

In base 125985 with $p=5$, forbidding a palindrome at the first step raises the shortest length for a second-step visit from 9 to **166 digits**. Exactly three inputs have that minimum. At width 331 the count already reaches 48,125,977,461.

| Exact $S$ | Smaller admissible widths | All widths from |
|---|---|---:|
| $\lbrace 1,2\rbrace$ | 9, 14, 15, 16 | 18 |
| $\lbrace 1\rbrace$ | 10, 11, 12, 13, 15, 16, 18, 19 | 20 |
| $\lbrace 2\rbrace$ | 166, 169, 173, 176 | 178 |

In contrast, in base 109 with $p=6$, every intermediate visit forces exactly the two times $1,4$. In base 503937 with $p=7$, it forces $1,2,3$. The [nine-digit family](visit-chain.md) realizes arbitrarily long initial runs as the base varies.

## Reading the data

Each row lists the base, delay, exact times, digits of one shortest input from left to right, and pairs `[width, count]`. If the minimum is $d$, the pairs give all nonzero counts below $2d$. Every width from $2d$ on is possible by [duplication](visit-search.md). The range excludes [palindromic inputs](pal-shift.md) and does not assert that a shift with no intermediate visit avoids every future palindrome.
