# A sharp bound for decimal growth and palindrome visits
**English** · [简体中文](decimal-trade.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Continue decimal reverse-and-add through all palindromes, with ordinary unpadded reversal. In the first $t$ additions starting from any positive integer let $g$ be the increase in width and $H$ the number of palindromic outputs. Let $H_0$ also count the starting term if it is a palindrome.

```math
H+2g\le t+5,\qquad H_0+2g\le t+6.
```

**Both constants are best possible.** Start with `10001` and take 17 steps. The width goes from 5 to 11. The ten palindromic outputs occur at steps 1, 2, 3, 5, 8, 9, 10, 11, 15 and 17. The start is a palindrome too. Even if palindromic starts are excluded the first constant is sharp. From `902110009` the first 14 steps give eight gains and three hits at steps 2, 7 and 11.

Write $D=t-2g$. Together with the [earlier bound](verified/appendix-orbit/README.md) this gives $H\le\min(2D+7,D+5)$. If $D$ stays bounded above along any unbounded sequence of times then the whole orbit has only finitely many hits, since $H$ never decreases. The [alternation theorem](decimal-deficit.md) also identifies the eventual growth pattern in this case.

## 1. The complete equality cases for 196

For 196 the stronger bound $H+2g\le t+1$ holds at all times.

| Value of $H+2g-t$ | Times $t$ |
|---:|---|
| 1 | 9 |
| 0 | 0, 2, 4, 8, 10 |
| At most $-1$ | All other times |

In particular, if there is a $k$-th visit at step $t\ge11$ then $2g\le t-k-1$. The following proof for 196 checks just the first 17 additions. It is independent of the [long computation](decimal-100m.md). Whether a first visit ever occurs remains open.

## 2. Why a short prefix suffices

Let $T(x)=x+\mathrm{rev}(x)$, let $G(x)$ be the width change in this step, and put $M(x)=1$ if $T(x)$ is a palindrome and zero otherwise. A price $F(x)$ between 0 and 5 depends only on at most 14 sums of opposite digits, read from outside in. The [certificate](../results/decimal_trade.xz) gives the inequality

```math
M(x)+2G(x)+F(T(x))\le1+F(x).
```

Summing cancels the intermediate prices. At step 17 from 196 the number is `1794102596`, there have been no visits and seven gains, and the price is 2. Hence $H+2g-t$ is at most $0+14-17+2=-1$ for every $t\ge17$. Direct checks settle the earlier cases.

Here is the finite test. Write $q_j$ for the sum of the two digits at offset $j$ from the ends. Continue past the centre even when the two readings overlap. Beyond the width both readings give zero. For a leaf at depth $k$, form

```math
L=\sum_{j=0}^{k-1}q_j10^j,\qquad
R_b=b+\sum_{j=0}^{k-1}q_j10^{k-1-j},\qquad b\in\{0,1\}.
```

Read the last $k$ digits of $L$ from right to left, padding with zeroes. Read the first $k$ digits of $R_b$ from left to right, retaining a new leading one if present. One of the two choices of $b$ gives the correct readings of the output. The increase in width is detected by $R_b\ge10^k$. Use agreement of the two readings as an upper bound on $M(x)$. Add them digit by digit to get the output sums. When these end before a leaf, use the maximum price of all completions. Both replacements can only make the test harder.

## 3. From a search to a Lean theorem

The [C++ search](../scripts/decimal_trade.cpp) refines prefixes where an inequality fails, then merges branches that can share a bound. The [Python reader](../scripts/decimal_trade.py) computes the two integers above for all 1,484,478 leaves, checking 2,968,956 choices. Sharing identical subtrees leaves 33,991 distinct internal nodes.

[Lean reads the carries](../formal/TradeCheck.lean) in the opposite direction on the high side. With high carry $h$ toward the outside, the possible sum $q$ and incoming carry $a$ satisfy $2q+a=19h+v$ for $0\le v<19$. A saved digit handles the one-position shift on gaining a digit. [Every real step](../formal/TradeLocal.lean) follows one of these branches. [The formal price](../formal/TradeValue.lean) takes the minimum bound seen on a path. The checker proves that each input bound can only decrease along the path, and the current output bound always suffices. This avoids trusting the packing or assuming the search was complete.

[The main theorems](../formal/DecimalTrade.lean) and [optimality examples](../formal/TradeBounds.lean) use no external graph assumption. The [generated Lean modules](../scripts/decimal_trade_proof.py) check all first sums and carries by kernel reduction. The [integer report](../results/decimal_trade.json) and [proof replay](../results/decimal_trade_lean.json) identify the same uncompressed tree. The last command regenerates the search and runs both kernel checkers, including a deliberately altered proof.

```sh
python3 -B -m unittest tests.test_decimal_trade
python3 -I -B scripts/decimal_trade.py
xmake -b decimal_trade
python3 -I -B scripts/decimal_trade.py --search --lean --jobs 3
```
