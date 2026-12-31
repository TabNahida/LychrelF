# Gaps between growing decimal palindromes

**English** · [简体中文](decimal-growing.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Two additions that each gain a digit and give a palindrome must be at least **101 steps apart**. If the earlier one is addition 29 or later, the gap is at least **121**. These are lower bounds. We have no example attaining either one.

Start at any positive integer $x_0$. To get $x_j$, add the decimal reversal of $x_{j-1}$, continuing through palindromes. The bit $g_j$ equals 1 for a width increase and 0 otherwise. A **growing palindrome** at step $j$ means that $g_j=1$ and $x_j$ is a palindrome. Palindromes on steps without growth can be much closer together. For example, $29$ gives $121,242,484$ on its first three steps. Only the first counts here.

## 1. A repeated growth record

A growing palindrome at $j\ge29$ forces the following [35 growth bits](decimal-dawn.md) beginning at $j$.

```text
10001010101010101001001010101010010
```

**This word cannot start again at any of the next 77 positions.** The second occurrence would not need to give a palindrome. The hypothesis on the first occurrence matters. We do not impose any condition on the intervening bits.

Consequently, if the growth bits have period $p$ from addition $a$ onwards, with $1\le p\le77$, there is no growing palindrome at or after $\max(a,29)$. This does not require that the digits themselves repeat. Nor does it assert the existence of such a trajectory.

For any run of $N$ additions, the number $C$ of growing palindromes satisfies

```math
121C\le N+140.
```

Indeed, only the first gap could be below 121. If there are at least two visits of this kind, the last occurs no earlier than step $1+101+121(C-2)$ of the run. The upper density is therefore at most $1/121$. The [bound for all palindromes](decimal-frequency.md) counts more visits.

## 2. Exact matches to seven schedules

Take any of the [seven words that occur in deep end matches](decimal-identify.md). Read the word cyclically from any phase. Starting **with** the addition that gives a growing palindrome, how many growth bits can agree with the word before the first disagreement? We impose no return of digits or sums. Phase zero is the leftmost bit of the linked table.

| Word | Maximum | Phase attaining it | Start | Maximum from step 29 |
|---|---:|---:|---:|---:|
| `01` | 2 | 1 | 29 | 2 |
| `0001` | 6 | 3 | 29 | 6 |
| `00001110001` | 6 | 6 | 29 | 6 |
| 53 A | **44** | 24 | 202200202909009909 | **10** |
| 53 B | **17** | 52 | 2009 | **10** |
| 34 | 12 | 33 | 29 | 12 |
| 21 | 3 | 2 | 29 | 3 |

The displayed starts attain the unrestricted maxima on the first addition. For the last column, every growing palindrome from step 29 on attains the indicated length with a suitable phase. The [example at step 29](decimal-dawn.md) supplies a single witness for all seven. In particular, **11 consecutive bits** following either 53-step pattern exclude a growing palindrome on their first step if its index is at least 29.

For the unrestricted case the [ten forced bits](decimal-outlook.md) leave just one phase each for 53 A, 53 B and 34. Write $q_i$ for the sum of the digits at depth $i$ from the two ends of the input. A growing palindrome requires $q_0=11$ and all sums in $\{0,11\}$, with zeros beyond the full width. Branch on the first few sums until each prefix rules out one bit more than the stated maximum. This takes 15, 4 and 3 prefixes respectively, each at most nine sums long.

At each step the sums and one inward carry determine the growth bit and the next sums. Try both carries. If the bit agrees, a prefix of the new sums must rule out the remaining bits. The [Lean proof](../formal/PulseBan.lean) checks 2,496 such branches, including the option to shorten a prefix. [All maxima and witnesses](../formal/DecimalPulse.lean) are checked by [two kernels](../results/decimal_growing_lean.json).

## 3. How the gap checks work

The bounds in Section 1 use a [finite computation](../results/decimal_growing.json) on necessary conditions. The checks there are separate from the Lean proof in Section 2. Number input times relative to the first marked addition, placing its input at time zero. For lag $s$, test the following possibilities.

* **1–100.** Require the binary choice of sums at both times 0 and $s$. At $s\ge28$ the second hit must already have the [six forced sums](decimal-dawn.md) $11,11,0,0,0,0$.
* **101–120.** Now suppose the first hit is at step 29 or later. Impose those six sums at both times and the 35 bits at the first time.
* **1–77.** Instead of requiring the second hit, prescribe only the second block of 35 bits. Conflicting overlaps alone eliminate 33 lags below 35. Lag 33 survives that simple comparison and fails the carry test.

A vertex at one time stores a whole prefix of sums. Edges record the carries across one addition. Extend every prefix by one column and keep only extensions supported along the entire time interval, by propagation from both ends. Every actual orbit gives a path by the [padded digit equations](decimal-padding.md), even for a one-digit input. In the third test the right endpoint can move left after propagation, keeping at least times 0 through $s$. This relaxes constraints. **Only an empty graph or incompatible bits count as an exclusion.**

The [first search](../scripts/decimal_growing.cpp) uses signed offsets and starts at the left. The [second search](../scripts/audit_decimal_growing.cpp) starts at the right and uses ordinary high and low carries, delaying the high digit on a growth step. It omits the ten-bit shortcut in the first test. Both exclude every stated lag using at most 18 columns. [Python](../scripts/decimal_growing.py) checks coverage and replays the [C++ forward proof search](../scripts/decimal_pulse.cpp) against the Lean branches.

```sh
xmake -b decimal_pulse
xmake -b decimal_growing
xmake -b audit_decimal_growing
python3 -I -B scripts/decimal_growing.py --lean
```
