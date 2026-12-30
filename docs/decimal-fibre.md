# Exactly 3,946 eight-digit middles meet after three additions

**English** · [简体中文](decimal-fibre.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Start with [this 87,252-digit decimal integer](../results/decimal_43622.txt). Write it as $Y(u)=P u Q$ where $P,Q$ each have 43,622 digits and $u$ has eight, padded on the left. The given middle is `05079696`. Set $J=T^3(Y(05079696))$, with $T$ denoting decimal reverse-and-add. **Exactly 3,946** choices of $u$ give this same $J$. Each recovers $P$ and $Q$ after 53, 106 and 159 additions.

The inserted lengths at those three checkpoints are 21, 42 and 63 digits relative to the original. Step 212 agrees for exactly 43,614 digits on the left and 43,615 on the right. A fourth return at the same depth therefore fails for all 3,946 starts.

[Parents and longest paths](decimal-history.md) classifies every parent of these 3,946 inputs. With no restriction on the ends, the longest path to $J$ has eleven steps.

## 1. All eight profiles

Read the opposite-digit sums of $u$ from its ends inward. The smallest middle is given with its zeros. Within a row each sum $q$ has $10-|9-q|$ ordered splittings, independently of the other three.

| Sums | $s$ | $y$ | Smallest middle | Count |
|---|---:|---:|---|---:|
| 2, 4, 2, 16 | 24376242 | 248643584 | `00079242` | 135 |
| 2, 4, 7, 2 | 24722742 | 249445484 | `00002742` | 360 |
| 2, 8, 12, 11 | 29322282 | 257544674 | `00329982` | 1,512 |
| 2, 8, 17, 6 | 29767782 | 258544574 | `00806982` | 378 |
| 6, 14, 2, 2 | 74222346 | 338544593 | `05002296` | 315 |
| 6, 14, 6, 16 | 74776746 | 339544493 | `05079696` | 735 |
| 6, 18, 12, 6 | 79267386 | 347643683 | `09306996` | 343 |
| 6, 18, 16, 11 | 79722786 | 348445583 | `09729996` | 168 |

These rows describe the entire inverse image of $J$ in the specified family. They also coincide with all the three-round **digit** returns in the [short-middle search](decimal-centers.md). That second claim uses the census. The inverse-image theorem has a separate proof.

## 2. A small calculation inside a large integer

Let $S_k(v)$ add $v$ to its reversal in exactly $k$ places. Take one extra digit from either end into the middle. The initial ten-digit block is `1`, then $u$, then `0`. For $s=S_8(u)$, the next three blocks have widths 10, 11 and 12. The surrounding carries give the following updates.

```math
\begin{aligned}
g_1&=1000000001+10s,\\
g_2&=40000000001+S_{10}(g_1),\\
g_3&=400000000000+S_{11}(g_2).
\end{aligned}
```

The [transfer lemma](../formal/CenterTransfer.lean) checks the unchanged outside pieces by comparison to a reference at each step. Since the block bounds hold for every input, the test is exactly $g_3=477339904267$. If $s\ge10^8$, the first and last digits of $g_2$ are both 4. Then $g_3$ ends in 8, a contradiction. For $s<10^8$, remove those two outside digits, now 4 and 3. The test becomes

```math
y=200000000+S_8(s),\qquad S_9(y)=733990426.
```

[Python](../scripts/decimal_fibre.py) works backwards. Of 840 candidates in the required interval for $y$, 16 survive the previous addition. Splitting their sums gives 14,641 candidates for $s$. Eight have an eight-digit preimage. [Lean](../formal/TripleArithmetic.lean) works forwards. It restricts the first sum to 2 or 6, checks [the remaining sums](../formal/TripleKeys.lean), and proves [the list](../formal/TripleList.lean) complete and free of repetitions.

## 3. Verification

The [exact inverse-image and return theorems](../formal/DecimalFibre.lean) use [the reference orbit](../formal/DecimalTripleReturn.lean). The [eight rows](../results/decimal_fibre.json), [orbit replay](../results/decimal_triple_lean.json) and [classification replay](../results/decimal_fibre_lean.json) are available separately. The formal statements stop at step 159. The fourth-round failure is checked by integer addition.

```sh
python3 -B -I scripts/decimal_triple.py
python3 -B -I scripts/decimal_fibre.py
python3 -B -I scripts/decimal_fibre.py --lean
```
