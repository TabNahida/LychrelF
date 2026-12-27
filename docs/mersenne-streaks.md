# Exact slow streaks in Mersenne bases and the exception at seven

**English** · [简体中文](mersenne-streaks.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Among bases $b=2^L-1$ with $L\ge2$, **seven is the only base** in which a single starting integer can sustain the slowest allowed growth for any prescribed finite number of increases, with the start chosen afresh for that length. This leaves open whether one integer can do so forever.

Begin with any positive integer. Each gap runs up to and including the next increase in digit count. Continue through palindromes. If the two outer digits sum to $s$ at the start and $s'$ at the end, a tight gap takes exactly $L+c(s')-c(s)$ additions, where $c(1)=0$ and $c(s)=1$ for $s\ge2$. This is the [maximum allowed by the outer pair](five-pairs.md#1-what-five-pairs-remember). Count a single digit twice.

## 1. Exact maxima on integers

| Base | Maximum consecutive tight gaps | Width of one attaining start | Pairs used to prove the upper bound |
|---|---:|---:|---:|
| 3 | 5 | 8 | 4 |
| 7 | Unbounded | Varies | No fixed number suffices |
| 15 | 15 | 18 | 7 |
| 31 | 9 | 16 | 5 |
| 63 | 8 | 12 | 5 |
| Every $2^L-1$ with $L\ge7$ | 8 | 13 | 5 |

The [data](../results/five_pairs.json) give the digits from most to least significant and every gap length. For example, the following 18 digits in base 15 give fifteen tight gaps. Their lengths are on the second line. The displayed widths are examples, with no minimality claim.

```text
1 0 12 8 0 0 12 0 11 14 9 14 9 1 14 14 0 0
5 4  4 4 4 4  4 4  4  3 5  4 4 4  4
```

The [all-exponent proof](mersenne-caps.md) gives the full last row and shows that each finite maximum $K$ drops by one after growth. The resulting lower bound $K/(KL-1)$ for the limit inferior of digit count divided by elapsed steps gives $15/59$ in base 15, $9/44$ in base 31 and $8/47$ in base 63. The [uniform construction](scale-digits.md) and the [shorter examples](../results/scale_digits.json) give attaining starts.

## 2. How many pairs are necessary?

A free carry from the interior can produce paths that do not correspond to integers. In base three, three pairs allow six tight gaps. Four reduce the maximum to five. In base 15, six pairs allow nineteen, but seven reduce the maximum to fifteen. These local maxima are exact by finite search.

To exclude an indefinitely repeating tight run, three pairs in base three and six in base 15 are necessary and sufficient. For necessity the following smaller graphs already have tight loops. Each word specifies the incoming carries for one gap in time order.

| Base | Initial sums | Successive carry words |
|---|---|---|
| 3 | `2 1` | `00` |
| 15 | `1 0 26 24 12` | `01000 1110 0000 1000 010` |

For every $L\ge5$, the [general theorem](five-pairs.md) proves that five pairs are necessary and sufficient. In base seven take $A_7(0,m)$ from the [end recurrence](end-recurrence.md) with $m$ larger than the desired number of gaps. Its outer sum is 8 at each return. The first step of every three-step round increases the length and resets the sum to 2. The other two steps add no digits. Starting one step after the original input therefore gives as many tight gaps of length three as requested. This finite construction uses up the central block.

## 3. What the finite checker verifies

[C++](../scripts/five_pairs.cpp) either produces a path or records an obstruction $(x,k)$, meaning that no choice of carries allows $k$ tight gaps from the sum prefix $x$. A longer prefix projects to a shorter one by making its next carry free. Each row of the table encodes $x$ in radix $2b-1$.

[Python](../scripts/five_pairs.py) recomputes the two blocks as integers. It tests both internal carries. Each possible first tight gap must end at a prefix already ruled out for $k-1$ further gaps. At $k=1$ there must be no tight gap. This is an induction on $k$, with shorter prefixes at the same $k$ available first. A second check starts with outer sums 1, 2, 3 and expands every prefix without a rejection until all branches close. Larger outer sums cannot start a tight gap.

For a prefix of $d$ sums, the projection works at all widths at least $2d-1$. At equality the last pair overlaps at the central digit. Choose the incoming high carry equal to the carry reaching the center from below. Both copies compute the same central digit. For every prefix still open, the verifier also tries widths $2d-1$ and $2d$ directly. One canonical representative per sum vector and width suffices, since every such input has the same first image and starting outer sum.

The finite certificates are checked computationally. The [Lean replay](../results/five_pairs_lean.json) covers the general bound and the four-pair cycle.

```sh
xmake -b five_pairs
python3 scripts/five_pairs.py --search --lean
```
