# A column test can cross the end of a decimal integer

**English** · [简体中文](decimal-padding.zh-CN.md) · [Topic index](topics.md)

**The digit equations hold at every depth, including the first missing digit.** This removes the initial width restrictions from the [eight-reading](decimal-reset.md) and [seventeen-reading](decimal-seventeen.md) tests. It also lets us use an arbitrarily wide local exclusion on an ordinary integer, however short the input.

## 1. Where a zero matters

Reverse the ordinary decimal digits of a positive integer $x$ and add to obtain $y=T(x)$. Only after choosing each number's own width, read a missing digit from either end as zero. For example, $158+851=1009$. At depth three the input sum is zero and the **output sum is ten**. Artificially writing a leading zero before reversing would give a different operation.

Write $w$ for the input width, $g$ for its increase and $d=10^g$. At depth $j$ (starting at zero) let $q_j$ be the input sum, $h_j,l_j$ the output digits, and $B_j,C_j$ the ordinary carries out of the first $w-j$ low columns and the first $j$ low columns, respectively. A negative column count means zero columns. The high digit of the old column lands at $j+g$.

```math
q_j+B_{j+1}=10B_j+h_{j+g},\qquad q_j+C_j=l_j+10C_{j+1}.
```

For $j\ge w$ the first equation is zero on both sides, since the new width is $w+g$. This argument works in every base. In decimal the signed offset $a_j=gh_j-B_j$ now gives the [fixed-depth equations](decimal-panel.md) everywhere.

```math
q_j+10a_j=dh_j+a_{j+1},\qquad q_j+C_j=l_j+10C_{j+1}.
```

At $j=w$ the cut is $(0,0)$ on a flat step or $(y\bmod 10,1)$ on growth. All cuts strictly farther in are $(0,0)$. A neutral cut satisfies $a_j=dC_j-1$, so it can occur at the boundary precisely on growth with last output digit nine. It cannot occur beyond it. At the boundary the output begins with one and ends with nine.

## 2. What an exclusion proves

Every positive integer gives a legal strip of any prescribed number of columns at every time. A failed local test therefore excludes a real orbit without waiting for it to get longer. For instance, if the eight readings force the sum to nine, both digits must actually be present then. A surviving strip can still violate reflection, the leading digit or a carry condition elsewhere.

[Lean](../formal/StripPadded.lean) proves the high digit identity, the complete cell equation, the eight-reading rule and the nonpalindrome warning with no separate width premise. The stronger [seventeen-reading theorem](../formal/ReadFinal.lean) uses these equations. The [replay](../results/decimal_seventeen_lean.json) includes both checks and a rejected proof mutation. [Tests](../tests/test_decimal_seventeen.py) cover the boundary through 9,999.

```bash
python3 -I -B scripts/decimal_seventeen.py --lean
python3 -B -m unittest tests.test_decimal_seventeen
```
