# Seven decimal pairs can exclude exactly 46 additions

**English** · [简体中文](decimal-seven-pairs.zh-CN.md) · [Topic index](topics.md)

Take `6000099000369962959`. Add its decimal reversal, then keep doing the same. Its first palindrome occurs on step **47**. Keep only its seven outer sums $15,5,9,2,6,18,18$. Any input with these seven sums, regardless of the middle, avoids palindromes on steps 1 to 46.

```text
883796667726627958723327859726627766697388
```

## 1. The largest minimum

Read seven pairs of digits from the outside in and add each pair without carrying. The resulting word $q$ has entries between 0 and 18, encoded as `0` through `9` and `A` through `I`. Its first entry is positive. For a fixed $q$, minimize the first **positive** palindrome time over all starts of width at least 14 with those sums. Write $h(q)$ for this minimum. The input itself may be a palindrome.

| Minimum $h(q)$ | Number of words |
|---:|---:|
| At most 45 | 846,825,741 |
| 46 | 107 |
| 47 | 10 |
| **Total** | **846,825,858** |

For [six pairs](decimal-six.md) the maximum was 39. Seven raise it to **47**. Every one of the $18\cdot19^6$ words has a completion hitting by step 47. This puts no deadline on an individual orbit. For the first row of the table we give an upper bound per word. The two other rows are exact, with a lower proof and a matching example for every word.

The ten words at 47 and their shortest witnesses are listed below. Every example reaches the palindrome printed above.

| Word | A shortest witness | 19-digit starts hitting at 47 |
|---|---:|---:|
| `F5926II` | `6000099000369962959` | 1,829,520 |
| `F592FII` | `6000699000369992959` | 1,045,440 |
| `F5I26II` | `6090099000369962959` | 182,952 |
| `F5I2FII` | `6090699000369992959` | 104,544 |
| `F5IB6II` | `6092099000369969959` | 487,872 |
| `F5IBFII` | `6092699000369999959` | 278,784 |
| `FEI26II` | `6590099000369962999` | 152,460 |
| `FEI2FII` | `6590699000369992999` | 87,120 |
| `FEIB6II` | `6592099000369969999` | 406,560 |
| `FEIBFII` | `6592699000369999999` | 232,320 |

Testing all middle lengths from zero to five gives no shorter hit. Each word has the same 12 successful five-digit profiles. The first two characters are further sums and the final character is the center digit. A sum $a$ has $\min(a+1,19-a)$ ordered digit splits. The first sum 15 already forces a positive leading digit. Multiplying the split counts and summing gives **4,807,572** shortest starts.

```text
630 666 684 6C0 6F6 6H4 F30 F66 F84 FC0 FF6 FH4
```

## 2. Why all ten families meet after two additions

Use the **same** central string $V$ of length $r$ in all ten families. It may be empty and may contain leading zeros. Let $R_r(V)$ reverse exactly $r$ digits, and let $Z$ be the value of $V$. Define two place-value sums.

```math
A=\sum_{i=0}^{6}q_i10^{6-i},\qquad B=\sum_{i=0}^{6}q_i10^i.
```

The first sum with the reversal is $A10^{7+r}+(Z+R_r(V))10^7+B$. For each of the ten words write $A=10H+8$ and $B=10^7+L$. The output consists of the seven digits of $H$, the $r+1$ digits of $M$ and the seven digits of $L$, in that order. The middle block is

```math
M=8\cdot10^r+Z+R_r(V)+1.
```

The two outer blocks depend on the word. Their opposite sums are always `6BEB8FI`. In particular, $H+R_7(L)=7251968$ and $L+R_7(H)=19592516$. The second addition gives

```math
7251968\cdot10^{8+r}+(M+R_{r+1}(M))10^7+19592516.
```

This integer depends only on the middle. [Lean proves the entire common tail](../formal/SevenMerge.lean) for all choices of the outer digit splits. The [inverse calculation](../scripts/decimal_seven_pairs.py) also recovers exactly these ten words from the specified growth, inner contribution and seven output sums, for either high carry.

## 3. Proofs and the complete count

The [proof for 47](../formal/DecimalFortySeven.lean) and the [certificate for 46](../results/decimal_seven_pairs_lower.txt.xz) work even if the two readings overlap. For a lower bound, keep both possible high carries and exhibit an unequal pair on each branch. A forced zero carry may be used at the exact cut where it is proved. Another option is to split the current input into all 19 values of the next sum. Every finite integer is covered, including short ones when read in both directions and padded with zeros. The step-46 certificate uses 20,183 nodes, including 418 splits and 18 forced carries.

[The step-47 report](../results/decimal_seven_pairs_lean.json) includes the two-step identity. [The step-46 report](../results/decimal_seven_pairs_46_lean.json) covers each of the 107 exact minima. Both use `leanchecker` and `nanoda_bin` and include a negative test with a damaged proof. The **coverage of all words** and the shortest-length counts are separate finite computations.

The [short table](../results/decimal_seven_pairs_short.txt.xz) uses 1,083 consecutive blocks of 781,926 words, in base-19 order starting at `1000000`. Each row gives the block number, a SHA-256 digest of the expanded list and the remaining codes after omitting hits among the first 638 candidates. The [C++ search](../scripts/decimal_seven_pairs.cpp) reconstructs those omitted codes. The [independent checker](../scripts/audit_decimal_seven_pairs.cpp) uses the opposite digit split and ordinary addition to replay every nonzero code.

A zero points to the [second table](../results/decimal_seven_pairs.txt.xz). Its 142,890 rows give an integer word index, a first hit and a middle code, ending in `_` for an empty center or in a digit. Python matches these indices exactly to the zeros, replays the starts as integers and checks the [counts and block digests](../results/decimal_seven_pairs.json). A failed search does not prove a lower bound.

## 4. Reproduction

```sh
xmake -b decimal_seven_pairs
xmake -b audit_decimal_seven_pairs
python3 -I -B scripts/decimal_seven_pairs.py --lookup F5926II
python3 -I -B scripts/decimal_seven_pairs.py --part 0
python3 -I -B scripts/decimal_seven_pairs.py
python3 -I -B scripts/decimal_seven_pairs.py --verify --jobs 8
python3 -I -B scripts/decimal_seven_pairs.py --lean
```

The default check reads the compact records, checks the lower certificate for 46 and replays the second table. Use `--verify` to replay every short witness as well, or `--full` to repeat the search through three additional pairs in place of expanding saved codes. Use `--part` with a block number from 0 to 1082 for a smaller check.
