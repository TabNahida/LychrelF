# When both original halves reappear within twelve steps

**English** · [简体中文](decimal-halves.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** A decimal number can repeat thousands of digits at both ends every eleven steps. Can the two ends cover the whole starting number? At spacing eleven there are just **2,820** such starts, none longer than 115 digits. At spacing twelve there are **39 infinite families**. In the stable range each admissible even width has a unique solution, with `747` inserted exactly in the middle.

Write $T$ for reverse-and-add. Start with a $D$-digit positive integer $x$, $D\ge2$. Keep the first and last $d=\lfloor D/2\rfloor$ digits of $x$ fixed. Check them at times $p,2p,3p,\ldots$ until the first failure, continuing the arithmetic through palindromes. An initial center digit is free to change. Check **the original halves** even as the number grows.

## 1. Complete counts

Count an input once if it passes the first check. For each parity the table also gives the most consecutive successes attainable by any one input. The last column weakens every check to equality of the sums of the $d$ opposite pairs. At spacing ten the odd-width limit changes from one to four.

| $p$ | Even starts | Odd starts | Most rounds, digits (even / odd) | Most rounds, sums (even / odd) |
|---:|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 / 0 | 0 / 0 |
| 2 | 4 | 38 | 4 / 7 | 4 / 7 |
| 3 | 2 | 12 | 1 / 2 | 1 / 2 |
| 4 | 11 | 90 | 2 / 3 | 2 / 3 |
| 5 | 2 | 30 | 1 / 2 | 1 / 2 |
| 6 | 1 | 14 | 1 / 2 | 1 / 2 |
| 7 | 18 | 82 | 2 / 2 | 2 / 2 |
| [8](decimal-insertions.md) | $\infty$ | $\infty$ | **10 / 18** | **10 / 18** |
| 9 | 42 | 566 | 6 / 7 | 6 / 7 |
| 10 | 0 | 27 | 0 / 1 | 0 / 4 |
| 11 | 278 | 2,542 | 5 / 6 | 5 / 6 |
| 12 | $\infty$ | $\infty$ | 1 / 3 | 2 / 3 |

For a single check, the digit counts also count distinct sum sequences with the initial center specified. All splits with the same sums give the same first image and hence the same image at step $p$. If the sums return, taking the split from that image gives the unique input with a literal match. The number of inputs passing only the weaker test can be much larger.

The [finite table](../results/decimal_halves.tsv) contains **5,578** pairs $(p,x)$ and their exact run lengths. These are all solutions outside the spacing-eight case and the 39 families below. A start can occur at several spacings. Of the finite entries, 1,819 have spacing twelve. The [full data](../results/decimal_halves.json) include counts by width and round, least examples and the families.

## 2. What happens every twelve steps

At **even widths from 136** and **odd widths from 139**, the following table is exact. The column for step 24 requires both checks to pass. No third check succeeds in this range.

| $D$ modulo 6 | Step 12 | Through step 24 |
|---:|---:|---:|
| 0, 4 | 0 | 0 |
| 2 | 1 | 0 |
| 1 | 11 | 1 |
| 3 | 18 | 0 |
| 5 | 9 | 0 |

The cutoffs are sharp. Width 134 gives four even solutions, one inserting `747` and three inserting `999`. Width 137 gives eleven odd solutions instead of nine. Two particular families start much earlier.

- At every width $80+6j$, $j\ge0$, there is a solution inserting `747`.
- At every width $79+6j$ there is one with center `6` → `8142` → `8184471`. Here is its first member, with spaces separating the two 39-digit ends from the center.

```text
104668307730317718668595049380464056939 6 993855046518295058585780880214770276650
```

## 3. How to generate every family

Use `frames` in the data. Row $i$ consists of $H_i,U_i,V_i,L_i$ with lengths 34, 9, 9, 34. Indices start at zero and wrap modulo 12. Each entry in `templates` gives a phase $i$ and a center $C$. Its first member is $H_i C L_i$. The much shorter `middle` list gives the changing part between the two original halves, starting at time zero.

To add six digits, use row $r=i-4$. Write $U_r'$ for the first three digits of $U_r$ and $V_r'$ for the last three of $V_r$. Replace the word as follows, then use phase $r$ for the next extension.

```math
H_i C L_i \longmapsto H_r U_r' C V_r' L_r .
```

Why does this preserve the middle? Let brackets denote a fixed-width word's value, with a star for reversal. With the width increments $g_i$ given by `000100010001`, the border equations are

```math
[H_i]+[L_i^*]-10^{g_i}[H_{i+1}]=a_i,\qquad
[L_i]+[H_i^*]-[L_{i+1}]=10^{34}c_i .
```

The extended 37-digit ends satisfy the same equations with 37 replacing 34 and **the same** $a_i,c_i$. At every step the central arithmetic on a word of length $m$ therefore still adds its reversal and $10^m a_i+c_i$. The output width stays $m+g_i$. The two added triples return after twelve steps. Three extensions insert the full $U_i,V_i$. Extension is injective since the outside 34-digit ends identify the phase and one can remove the triples.

## 4. Why the list is complete

Use the [outside-in construction](decimal-insertions.md) at each spacing. A state is the set of all compatible width schedules and carry data after reading a sequence of outside pairs or their sums. For each further label take the union of the possible transitions. The empty center and each single digit can now be tested directly at every state. After each success keep the same state and update the middle, so different rounds are free to use different schedules.

Let $f_d$ count paths to **each** state after $d$ labels. One fixed matrix takes $f_d$ to $f_{d+1}$. For the finite cases this vector reaches zero. For spacing twelve the machines have 52,348 and 44,803 states. Both give $f_{71}=f_{74}$, so **all** counts repeat with period three from depth 71. The counts of accepted words settle slightly earlier. The 39 distinct representatives at depths 69, 70, 71 extend injectively to meet every later first-success count. The double family fills every later second-success count. Shorter solutions and the first failure of every finite entry were checked by ordinary integer addition.

[C++](../scripts/decimal_insertions.cpp) enumerates all binary width schedules. [Python](../scripts/decimal_halves.py) uses cyclic schedules and checks the same counts and run lengths. [Lean](../formal/DecimalHalves.lean) proves the two displayed families and the simultaneous lower bounds of 11, 18 and 9 distinct odd-width inputs at all indicated lengths. The [general proof](../formal/FullHalves.lean) recovers a distinct key from each integer. [Both kernels replayed it](../results/decimal_halves_lean.json). The upper bounds use the finite calculations. These matches alone do not imply permanent avoidance of palindromes.

```sh
xmake -b decimal_insertions
python3 -B -I scripts/decimal_halves.py --search
python3 -B -I scripts/decimal_halves.py --lean
```
