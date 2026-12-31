# Each 32 extra decimal pairs can protect 228 more steps

**English** · [简体中文](decimal-wave.zh-CN.md) · [Topic index](topics.md)

For **every** $d\ge73$ there is a word of $d$ sums of opposite decimal digits with the following property. Split each sum into two digits in any way that keeps the leading digit positive. Leave the middle empty or put any finite string there, including zeros. Neither the starting integer nor any of the first

$$
\left\lfloor\frac{57d}{8}\right\rfloor-48
$$

reverse-and-add outputs is a palindrome. In particular $7d$ additions are protected for $d\ge384$. A specific family of **400-digit** starts reaches **1,378** additions with this guarantee. The interval grows with the prescribed ends. This construction gives no single finite start protected forever.

## Building the input

Write $d=73+i+32r$ with $0\le i<32$. In the [table](../results/decimal_wave.json), take `entries[i]`, with phase $p$ and time $s$. Select row $(p+4r)\bmod8$ of `rows`. Read the first 53 symbols once, then repeat the next 64 until you have $d$ sums. The alphabet is `0123456789ABCDEFGHI`. Each symbol is one sum, with `I` meaning 18. The guarantee for this word is

$$
s+228r+381.
$$

At $d=200$, take $i=31$, $r=3$, $p=5$ and $s=313$. The starting row is 1. Its first four sums are $17,5,0,2$. After 313 additions, three intervals of 228 and a final 381, the bound is 1,378. The first 1,345 gains alternate and the two outside digits differ after every one of them.

The [eight examples and exact counts](../results/decimal_wave.json) include one 400-digit integer for each starting phase. The sums are distinct across phases. The number of ordered splits of sum $a$ is $\min(a+1,19-a)$, less one at the first pair if $a\le9$. An additional middle of length $u$ multiplies every count by $10^u$.

| Starting phase | 400-digit inputs, lower bound | Last guaranteed step |
|---|---:|---:|
| 1 | $4.45\times10^{127}$ | 1,378 |
| 2 | $3.27\times10^{156}$ | 1,377 |
| All eight together | $3.84\times10^{156}$ | 1,371 |

The [four-pair test](decimal-tails.md) covers many more words with a shorter guarantee. Here the aim is a longer interval for a selected family. No optimality is claimed.

## Why the 228 steps repeat

Let $q_t(j)$ denote the sum at position $j$ in row $t$, with both indices beginning at zero and the phase taken modulo eight. Write $a_t(j)$ for the carry entering low column $j$ and $b_t(j)$ for the carry leaving high column $j$ towards the outside. The [column proof](../formal/WaveColumns.lean) verifies the two recurrences, the output digits and the growth bit $e_t$.

```math
\begin{aligned}
a_t(0)&=0,&a_t(j+1)&=\left\lfloor(q_t(j)+a_t(j))/10\right\rfloor,\\
b_t(0)&=e_t=t\bmod 2,&b_t(j)&=\left\lfloor(q_t(j)+b_t(j+1))/10\right\rfloor .
\end{aligned}
```

Every predicted output has outside digits $(1,7)$ on a gain and $(9,8)$ otherwise. Each input row has an odd sum in the first twelve positions. This excludes an initial palindrome even when the actual digits split differently.

The key identity holds at every $j\ge53$.

$$
q_{t+4}(j+32)=q_t(j),\qquad a_{t+4}(j+32)=a_t(j).
$$

Keep $m$ certain sums and a set of possible tails immediately inside them. At each step take the last non-nine $j<m$. It fixes the high carry leaving that column, regardless of what comes next. The outer $j+e_t$ output sums are certain. Compute the rest of every retained tail for both possible high carries entering its inner end. When trimming to at most twelve sums and at most 6,144 alternatives, keep every projected prefix. Dropping a whole alternative could invalidate the bound.

As long as $m\ge57$, there is a reset at or beyond position 53. Thus the identity shifts the **entire local addition**, including its incoming low carry. All choices give the same set of suffixes after translation. The original columns near the outermost digit need no shift. They follow their own predicted phase up to the reset.

At a join require 57 predicted sums in phase 6, then one of the following pairs of sums.

```text
6A  73  74  77  78  7B
```

- **Entry.** For depths 73 through 104 the 32 entry intervals end at this condition. Shifting by $32r$ pairs adds $4r$ to the phase and moves the join to $57+32r$.
- **Transfer.** Start in phase 2 with 89 predicted sums and those six choices. After 228 steps there are 57 certain sums and 900 tails of length six. Their first two symbols give exactly the six original choices. This check lifts to every deeper join. Repeating it $r$ times returns to the unshifted join.
- **Finish.** The same end calculation protects 348 further steps. To go farther, start again at the unshifted join. For each of its six words of length 59, [refine the paths](decimal-horizon.md) that could still reach a palindrome. Three passes leave no possible hit through 381. The six computations together visit 31,115,650 vertices across all passes. Only the first 348 steps of this last interval require alternating growth.

The entry table satisfies $\lfloor57(73+i)/8\rfloor\le s+429$. Since $57\cdot32/8=228$, this gives the stated bound at every depth.

## What has been checked

[Lean](../formal/WaveExamples.lean) proves unconditionally that every row has a finite realization at every positive depth with any given middle. It also proves a fixed integer of width $w$ cannot fit these prefixes past $w+63$ pairs, even allowing overlap and zero padding. The local [step](../formal/WaveStep.lean) and [translation](../formal/WaveLift.lean) theorems hold for arbitrary admissible sets of tails.

The [numerical bounds in Lean](../formal/WaveBound.lean) take `Checks` as a hypothesis. The finite entry intervals, one transfer and six terminal graphs are computed externally. [C++](../scripts/decimal_wave.cpp) uses packed sums. [Python](../scripts/decimal_wave.py) uses decimal integers and verifies the sets at the joins and the terminal graph statistics. The extra seven starting phases at depth 200 are computational. [Two proof checkers](../results/decimal_wave_lean.json) replayed 3,475 declarations and rejected a damaged proof.

The default command repeats the C++ checks. `--verify` adds the independent Python pass. Use `--part 0` through `--part 46` to replay the 32 entries, transfer, alternating finish, seven extra phases and six terminal graphs separately.

```sh
xmake -b decimal_wave
xmake -b decimal_refine
python3 -B -I scripts/decimal_wave.py --depth 200
python3 -B -I scripts/decimal_wave.py
python3 -B -I scripts/decimal_wave.py --verify
python3 -B -I scripts/decimal_wave.py --lean
python3 -B -m unittest tests.test_decimal_wave
```
