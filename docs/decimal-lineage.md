# All two-step sources at two points on the orbit of 196

**English** · [简体中文](decimal-lineage.zh-CN.md) · [Topic index](topics.md)

Let $T$ add a positive integer to its decimal reversal. At $n=50{,}000{,}000$ and $n=100{,}000{,}000$ put $z=T^{n+2}(196)$. We count **all** positive integers $x$ with $T^2(x)=z$, without prescribing a width, a growth pattern or any internal carries. The [earlier count](decimal-grid.md) fixed the carries at every second boundary.

Every such $x$ and its first image $y=T(x)$ are nonpalindromic. Together with the [checked orbit prefix](decimal-100m.md), this makes each $x$ Lychrel **if and only if** 196 is, under either convention about checking step zero. The calculation gives many equivalent starting points. Their common future is still unknown.

## 1. Exact counting results

The table shows **numbers of decimal digits**, including for the differences on the last three rows. The two implementations compared the complete integers before recording their [leading digits and SHA-256 digests](../results/decimal_lineage.json). All counts are of distinct integers.

| Quantity | 50 million | 100 million |
|---|---:|---:|
| Starts $M$ | 9,609,178 | 19,246,204 |
| First images $I$ of those starts | 2,358,029 | 4,766,221 |
| First images with a two-step source $S$ | 2,302,802 | 4,651,159 |
| Starts mapping to those images $U$ | 9,605,845 | 19,239,212 |
| Starts with a parent $A$ | 2,389,014 | 4,815,945 |
| All three-step sources of the target $B$ | 9,879,509 | 19,784,688 |
| Nonpalindromic roots $M-A$ | 9,609,178 | 19,246,204 |
| Starts whose siblings are all roots $M-U$ | 9,609,178 | 19,246,204 |
| First images with no two-step source $I-S$ | 2,358,029 | 4,766,221 |

In particular, at 100 million steps the proportion of starts with a parent is less than $10^{-14430258}$. First images that have **no** parent are outside $I$ and play no role here.

## 2. Why no other widths contribute

Write $w$ for the width of $T^n(196)$, respectively 20,696,760 and 41,388,546. Its two outer digits sum to 17 and 18. Thus the known first image has width $w+1$ and outer sum 8 and 9 respectively. An addition from this image either preserves the width and starts with 8 or 9, or gains one digit and starts with 1 and ends with 9. In the latter case a parent of the full width would have outer sum 9 and could not produce a leading 1. In the former case a shorter parent would have to produce a leading 1. This forces the width of **every** $y$ to be $w+1$.

For a fixed width the [column identity](../formal/KeyTransfer.lean) fixes the opposing sums $p_i$ of $y$ from $z$. Test a hypothetical equally wide $x$ by starting with both carries zero. At each pair try all input sums 0 through 18, excluding zero at the leading pair. Keep all two-bit carry states producing the prescribed $p_i$. Once the set is empty, deeper digits cannot help.

| First depth, counting from zero | 50 million | 100 million |
|---|---:|---:|
| No remaining equal-width state | 33 | 699 |
| Forced sum 9 in $x$ | 32 | 111 |
| Odd sum in $y$ | 3 | 0 |

It follows that all starts have width $w$, gain a digit and have the original outer sum. In particular the leading digit of $x$ is at least 8. Any parent therefore also has width $w$. The last two certificate rows rule out palindromes, since equal digits have even sum. The stored 768 outer sums suffice for these checks.

## 3. Two independent ways to count

The [C++ implementation](../scripts/decimal_lineage.cpp) uses the [two-step identity](decimal-keys.md). At depth $i$ record the high outgoing carry $U_i$, the low outgoing carry $C_{i+1}$ and the input sum $q_i$. Start at $t_0=0$. The difference $d=p_i-t_i$ determines the complete list of options.

| $d$ | $t_{i+1}$ | $(U_i,C_{i+1},q_i)$ |
|---|---:|---|
| $0\le d\le9$ | $d$ | $(0,0,d)$ or $(1,1,d+9)$ |
| $-1$ | $10$ | $(0,1,9)$ |
| $10$ | $-1$ | $(1,0,9)$ |

Require $U_0=1$ and $C_0=0$. When $q_i=9$, require $U_i=U_{i+1}$ and $C_{i+1}=C_i$. All other sums force their outgoing carries directly. At even width the streams meet. At odd width the fixed central digit determines the middle column. These conditions suffice because they realize every ordinary addition column, hence the prescribed sums of the first image. Each sequence of sums corresponds to one distinct first image.

The [Python check](../scripts/decimal_lineage.py) works directly with $a$, the current high digit of $y$ minus $U_i$, and $c=C_i$. It tries a high digit $h=a+U_i$, its partner $p_i-h$ and a new carry $c'$. Then $q_i=p_i-h+10c'-c$ and the next state is $(q_i-10U_i,c')$. It tests digit ranges and handles the center by its actual addition. This avoids the table of differences.

Both methods count unweighted paths and then weight by digit splits. For one more generation they use [four carry states or subsets of those states](decimal-grid.md), distinguishing the number of paths from the number of profiles admitting any path. The counts are computational results. Lean checks the two-step identity and uniqueness used above.

## 4. Reproduction

The short check verifies the stored width and parity certificates. Unit tests include direct enumeration through width five. For the much longer full comparison supply the two [transcripts or endpoint integers](decimal-100m.md) to the last command.

```sh
xmake -b decimal_grid
xmake -b decimal_lineage
python3 -I -B scripts/decimal_lineage.py --native
python3 -B -m unittest tests.test_decimal_grid tests.test_decimal_lineage
python3 -I -B scripts/decimal_lineage.py --long orbit50.txt orbit100.txt
```
