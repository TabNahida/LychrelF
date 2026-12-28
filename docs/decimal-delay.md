# How long do the first four opposite sums rule out a palindrome?

**English** · [简体中文](decimal-delay.zh-CN.md) · [Topic index](topics.md)

Consider the decimal starts `196196` and `393494`. Their outer sums, read inwards, are $7,18,7$. Both start by reaching `887887` and first hit a palindrome on addition **10**, at `17723432771`. Inserting *any* digits between the two three-digit blocks can never make a palindrome appear in the first nine additions. Prescribing one more pair with sum zero raises the earliest possible hit to **14**.

This is a limit on what the ends alone can establish. It gives no palindrome time for 196 itself. See the [longer zero buffers](decimal-guard.md) for a different guarantee for those inputs.

The [five-pair sequel](decimal-quints.md) gives the next complete table, with a maximum of 30 and four sharp examples checked by Lean.

## 1. A minimum for every sum word

Let $q_i$ be the sum of the digits at distance $i$ from opposite ends, starting at zero. Fix $q=(q_0,\ldots,q_{k-1})$ and allow any positive starting integer with at least $2k$ digits and these sums. The first sum ranges from 1 to 18, the others from 0 to 18. Minimize the first **positive** palindrome time over these starts and call the result $h(q)$. The middle may be empty, even or odd in length, and may start or end in zero.

| Pairs | Sum words | Largest $h$ | Words attaining it | Free carry predicts too early |
|---:|---:|---:|---:|---:|
| 1 | 18 | 2 | 8 | 0 |
| 2 | 342 | 8 | 4 | 0 |
| 3 | 6,498 | **16** | 7 | 125 |
| 4 | 123,462 | **22** | 10 | 3,419 |

The [complete table](../results/decimal_delay.txt) uses `0…9A…I` for sums 0 through 18. Its four fields give the prescribed sums, the minimum with free carries, the true minimum and one middle. In the last field all but the last character prescribe further sums. A final `_` means an empty center, a digit means a one-digit center. To expand the word, put the smallest legal digit on the left of each pair and the remainder on the right.

The seven slowest triples are `H82 H8B HH2 HHB HI0 HI1 HIA`. For example, `80009289` first reaches `8834698888964388` after 16 additions. The ten slowest quadruples are `CE90 HE93 HI16 HI1F HI57 HI5G HIA6 HIAF HIE7 HIEG`. At `CE90` the input `3500006000999` first reaches `89101784487278448710198` after 22 additions.

Every row has a witness of **at most 49 digits**. To use a different split of any of its pairs, note that the sum alone fixes its contribution to the first addition. For example, the table expands `7I7` to `190796`. Redistributing its third pair gives `196196` with exactly the same orbit from step one.

## 2. One bit linking two consecutive additions

From the ends of $x$ read the full word in both directions and then use zeros. Write $L_j$ for the carry entering low column $j$ and $U_j$ for the carry leaving the corresponding high column to the outside. Thus $L_0=0$ and $e=U_0$ is the growth bit. For $y=T(x)$ the new digits are

```math
\begin{aligned}
q_j+L_j&=10L_{j+1}+\ell_j(y),\\
q_j+U_{j+1}&=10U_j+h_{j+e}(y).
\end{aligned}
```

Here $h_j(y)$ denotes a high digit, distinct from the minimum $h(q)$. If $e=1$ the new leading digit is 1. A prefix of $k$ sums allows a forward scan for $L$ and two backward scans starting with $U_k=0$ or 1. Free choice at each step gives a lower bound. In a finite integer the next carry can be constrained.

```math
\begin{aligned}
e=1,\quad (U_k,L_k,h_k(y))=(1,0,0)&\Longrightarrow U_k(y)=0,\\
e=1,\quad (U_k,L_k,h_k(y))=(0,1,9)&\Longrightarrow U_k(y)=1.
\end{aligned}
```

For the first row, the contrary assumption $U_k(y)=1$ forces $\ell_k(y)=9$ and $U_{k+1}(y)=1$. In $x$, the two column equations now give $q_k=9$, $L_{k+1}=0$, $U_{k+1}=1$ and $h_{k+1}(y)=0$. This repeats the contradiction one column deeper, forcing nines forever in a word eventually zero. In the second row the assumption $U_k(y)=0$ forces $\ell_k(y)=0$ and $U_{k+1}(y)=0$. As $L_k=1$ the only possible sum is again 9, with $L_{k+1}=1$, $U_{k+1}=0$ and $h_{k+1}(y)=9$. The same descent applies.

## 3. Why looking farther in can still fail

For `A49` the free model predicts step 4. At **every** larger finite depth take `A4` followed by $m\ge1$ nines. Choose incoming high carries 1, 1, 0, 0. Writing a superscript for repetition, the next three words are

```math
(1,5,14,9^{m-1}),\quad (2,11,9,0^{m-1}),\quad (5,2,9,1,0,\ldots).
```

Truncate the last word to $m+2$ entries. Its sums produce no carries at step 4, giving matching ends throughout the inspected part. The first implication in Section 2 forbids the second 1. The real minimum is 6, attained by `100949` at `16999961`. Thus taking the minimum over all extensions to any single finite depth cannot repair the free-carry bound.

## 4. Verification and scope

To prove a lower bound, discard a branch as soon as a known pair differs at the proposed hit. To rule out a whole interval, require a mismatch at each step and continue on every allowed branch. If this fails, split the *initial* sum word into all 19 extensions and repeat. The two scans above hold even at overlapping positions by reading the entire word before padding. Unrestricted splitting therefore also covers a center digit, a short middle and every longer middle.

[C++](../scripts/decimal_delay.cpp) searches for completions at the resulting lower bound. It records the growth and the two boundary corrections for each step. A breadth-first search peels off one further pair at a time and tries both an empty center and a single digit. The upper bound needs only the resulting integer. [Python](../scripts/decimal_delay.py) recomputes the lower bound using whole decimal blocks and checks all 130,320 integers. Four-pair inputs needed at most nine pairs in this calculation. See the [distributions and examples](../results/decimal_delay.json).

For three pairs, [the Lean theorem](../formal/DelayCatalogue.lean) proves every minimum, including every upper witness and the exact seven slowest triples, for ordinary reverse-and-add. It uses the [first carry rule](../formal/DecimalDelay.lean) alone and a [decimal reversal checker](../formal/DecimalWitness.lean). Two [independent kernel replays](../results/decimal_delay_lean.json) check 22,529 declarations. The four-pair result is checked computationally. The goal is the earliest hit, with no requirement to minimize the number of digits.

```sh
xmake -b decimal_delay
python3 -I -B scripts/decimal_delay.py
python3 -I -B scripts/decimal_delay.py --search
python3 -I -B scripts/decimal_delay.py --lean
python3 -B -m unittest tests.test_decimal_delay
```
