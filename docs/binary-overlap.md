# Which binary Lychrel numbers have parents of two widths?

**English** · [简体中文](binary-overlap.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** The smallest strict binary Lychrel number with parents of two different widths is $1010010001_2=657$. It is the only ten-bit example. Both expressions below use decimal integers, with reversals taken in binary.

```math
584+73=657=414+243.
```

Call $x$ a parent of $y$ when $x>0$ and $T(x)=x+\mathrm{rev}_2(x)=y$. The two widths of parents for a $D$-bit output are necessarily $D$ and $D-1$. The complete existence classification is

| Which times must avoid palindromes? | All possible output widths |
|---|---|
| Strict, $t\ge0$ | $D=10$ or $D\ge12$ |
| VanLandingham, $t\ge1$ | $D=6,8,10$ or $D\ge12$ |

The bit missing between 10 and 12 is a real gap. All four eleven-bit outputs with two parent widths hit palindromes by the eighth addition. The [larger power-of-two bases](radix-shift.md) have no gap once seven digits are reached.

## 1. All short outputs

There are exactly 15 such outputs below 12 bits. The table gives the **first positive** palindrome time for those with one. A dash means no palindrome ever occurs at a positive time. Four of the five outputs with a dash are already palindromes at time zero.

| Bits | Outputs in increasing order | First positive times |
|---:|---|---|
| 4 | `1001` | 2 |
| 6 | `101101` | — |
| 7 | `1010001` | 2 |
| 8 | `10011001`, `10111101` | 10, — |
| 9 | `100101001`, `101100101` | 2, 4 |
| 10 | `1001001001`, `1010010001`, `1010110101`, `1011111101` | 2, —, —, — |
| 11 | `10010001001`, `10100011001`, `10101010101`, `10111001101` | 2, 8, 2, 6 |

For each input width, branch on the bits following the leading one. At a leaf mark bit $x+\mathrm{rev}_2(x)$ in an integer mask. Intersect masks for adjacent widths. The result is checked against the table in [BinaryOverlap.lean](../formal/BinaryOverlap.lean). Separately [Python](../scripts/binary_overlap.py) computes sets by integer reversal and compares them to the [paired graph](two-widths.md).

Write $A(j),V(j,k)$ as in the [radix-shift proof](radix-shift.md). After three additions the five outputs with dashes, in table order, reach $A(1),V(1,1),A(3),A(3),V(1,3)$. In particular the strict ten-bit example and the palindrome $1010110101_2$ merge. Parents of a palindrome target necessarily see a palindrome after one addition.

## 2. Twelve through nineteen bits

Each row includes both parent widths in the [Lean proof](../formal/BinaryFamilies.lean). The path to the displayed entrance has no palindrome.

| Bits | Strict target | Steps | Entrance |
|---:|---|---:|---|
| 12 | `101001110001` | 11 | $A(6)$ |
| 13 | `1010011011001` | 3 | $G(0)$ |
| 14 | `10100011010001` | 3 | $A(5)$ |
| 15 | `101110001101101` | 5 | $A(6)$ |
| 16 | `1010010110110001` | 7 | $A(7)$ |
| 17 | `10100101100101001` | 9 | $A(8)$ |
| 18 | `101001111101001001` | 7 | $A(8)$ |
| 19 | `1010011111101001001` | 5 | $A(8)$ |

For the thirteen-bit row let $`G(k)=10\,1^k\,101000101101\,0^k\,00`$. In this notation exponents repeat a bit. Insert $k$ bits just inside each two-bit end of the following four words. The table lists the high and low inserted bits.

```math
\begin{array}{c|cc}
1010100010110100&1&0\\
1101010111001001&0&1\\
10110100101110100&1&0\\
11100011010100001&0&1
\end{array}
```

The phases all have unequal ends. Addition goes down the table and from the last word to the first with $k+1$. This proves $T^4(G(k))=G(k+1)$ by equality of the quadratic coefficients in $2^k-1$.

## 3. All longer outputs

For $k\ge0$ the following target has $20+k$ bits. Five additions take it to a strict family.

```math
Y(k)=10100\,1^{k+7}\,01001001,\qquad
T^5(Y(k))=10\,1^{k+10}\,01\,0^{10}=V(8,k).
```

Each intermediate word in [BinaryFamilies.lean](../formal/BinaryFamilies.lean) has a single stretch of $k$ extra ones. Its first three digits differ from the reversed last three, and each addition reduces to an affine identity in $2^k$.

The first seven opposite sums are $1,0,0,1,2,1,0$ in the longer input and $1,2,1,2,1,1,0$ in the shorter one. Fill the interior with ones. An outer sum 1 has a unique split. Each later sum 1 has two. Hence there are exactly **four longer and eight shorter parents**, all strict.

## 4. Verification

The [two-kernel replay](../results/binary_overlap_lean.json) covers the full classification under both conventions, uniqueness at ten bits, and the large family with its two exact counts. The [short table](../results/binary_overlap.json) includes the first positive palindrome times. The Lean exclusion needs one positive palindrome per excluded target. Python checks the first such time.

```sh
python3 scripts/binary_overlap.py --lean
python3 -m unittest tests.test_binary_overlap
```
