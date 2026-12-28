# Five decimal pairs can rule out the first 29 additions

**English** · [简体中文](decimal-quints.zh-CN.md) · [Topic index](topics.md)

Read the sums of opposite digits of `900000000017192441199` from the outside in. The first five are $18,9,1,1,4$. **Keep just these sums and replace the entire middle by any decimal string.** No positive addition through step 29 can produce a palindrome. The displayed 21-digit number first reaches `49947954548924325652342984545974994` on step 30.

As in the [one-to-four-pair classification](decimal-delay.md), take all inputs of length at least ten with the given sums $q$ and minimize their first **positive** palindrome time. Denote this minimum by $h(q)$. A starting palindrome is allowed. The bound concerns what follows from these sums alone. It puts no upper limit on the first hit of any particular start.

## 1. Exactly four words reach the maximum

Of the $18\cdot19^4=2{,}345{,}778$ choices, 27 have minimum 29 and four have minimum **30**. The following four witnesses all reach the same palindrome shown above. The notation uses `A` through `I` for 10 through 18.

| Word | Opposite sums | Witness checked in Lean |
|---|---|---:|
| `I9114` | 18, 9, 1, 1, 4 | `900000000017192441199` |
| `I911D` | 18, 9, 1, 1, 13 | `900040000017192491199` |
| `I91A4` | 18, 9, 1, 10, 4 | `900100000017192449199` |
| `I91AD` | 18, 9, 1, 10, 13 | `900140000017192499199` |

Let $d(q)$ be the earliest match of all five outer pairs in a model that chooses the incoming high carry independently at every step. It gives the right time for 2,246,327 words. It predicts too early for **99,451**. The largest error is **22** for 16 words, including `B886D` and `G5670`. Both have $d=6$ and $h=28$. An integer for the former is `2000400002410096889`.

## 2. How to check every minimum

The [compressed table](../results/decimal_quints.txt.xz) lists `q d h middle` in base-19 order. In the last field read all but the final character as further sums, then use `_` for an empty center or a digit for a one-digit center. Split each sum using the smallest permitted left digit, requiring the first digit to be positive. The [Python checker](../scripts/decimal_quints.py) expands each row and recomputes every addition with integers. The resulting witnesses have 10 to 199 digits. Some differ from the shorter Lean examples. Their lengths need not be minimal.

The [independent C++ verifier](../scripts/audit_decimal_quints.cpp) checks the other direction. Compute the two successors $q'_0,q'_1$ by evaluating both orientations of a decimal block. Require $d=1$ if either transition matches every digit pair. Otherwise require

```math
d(q)=1+\min\{d(q'_0),d(q'_1)\}.
```

Positive labels satisfying all equations give exact distances. Each minimizing step reduces the label by one, and no other step can reduce it faster. Use these distances to stop a branch when too few additions remain. For each row exclude steps 1 through $h-1$ using both [carry implications](decimal-delay.md). When this is inconclusive, split the **initial** sums into all 19 possible extensions and start again on every child. Reading the full number from each end followed by zeros covers even the overlap of the ends and short centers.

| Deepest pair used | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Words | 2,265,587 | 68,421 | 8,991 | 1,895 | 748 | 124 | 4 | 8 |

## 3. Why the eight deepest cases need two extra steps

Take `D264B` and independently replace 2 by 11, 6 by 15 or 4 by 13. All eight words have the same 29 possible boundary histories at step 15, none at step 16, and a witness at step 17 using `182` as the last field. For `D264B` this gives `400020028194629`. The [report](../results/decimal_quints.json) also records a second exclusion of step 15 that does not impose any limit on the length of the middle.

A history gives a triple $(e,a,c)$ for each addition. For a middle of width $m$ and value $x$, keep exactly $m+e$ positions, including zeros, and require the next middle to fit there. Here $e$ is the growth bit, $a$ the high block left after removing the prescribed digits and $c$ the low carry. The reversal $R_m$ uses exactly $m$ positions.

```math
0\le x'=x+R_m(x)+10^m a+c<10^{m+e}.
```

Test an empty center and all ten one-digit centers. For longer middles let $s$ be the current outer sum of the middle. If $H,L$ are its next high and low digits, replace the row by

```math
L=(s+c)\bmod 10,\qquad a'=s+10a-10^eH,\qquad c'=\lfloor(s+c)/10\rfloor,\qquad s'=H+L.
```

Start with all 19 sums, keep child rows with $-1\le a'<10^e$ and $0\le c'\le1$ and require $H=L$ in the last row. Each edge of the resulting graph removes a pair from the initial middle. No vertex accepts a center. From the 29 roots there are 491 vertices, 762 edges labelled by the initial sum and no path longer than six edges. This rules out every finite completion at step 15.

## 4. Reproduction and formal scope

[Lean](../formal/DecimalThirty.lean) checks the universal exclusions and four 21-digit witnesses in the first table. It splits once into all possible sixth sums and shares subproofs. [The carry proofs](../formal/DecimalLocks.lean) cover both directions of the restriction. Two [kernel replays](../results/decimal_quints_lean.json) checked 3,893 declarations including dependencies. The full classification and the count of four maximizers use the computational audit. The [search](../scripts/decimal_delay.cpp) can limit the number of candidates while finding an integer. That limit never enters the proof of exclusion.

```sh
xmake -b decimal_delay
xmake -b audit_decimal_quints
python3 -I -B scripts/decimal_quints.py
python3 -I -B scripts/decimal_quints.py --search
python3 -I -B scripts/decimal_quints.py --lean
python3 -B -m unittest tests.test_decimal_quints tests.test_decimal_delay
```
