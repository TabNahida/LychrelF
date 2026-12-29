# A short decimal carry pattern forces a sum of nine

**English** · [简体中文](decimal-reset.zh-CN.md) · [Topic index](topics.md)

**Eight readings suffice.** Suppose the cut after the first $j$ pairs is [neutral](decimal-lock.md) for the next eight additions. The growth bits and low carries below force the sum at index $j$ to be nine **at time 7**. The star permits either growth bit. At least $j+2$ digits must be present at the start.

```text
t       01234567
growth  1000010*
carry   10011101
```

If the cut remains neutral, that sum stays nine and the cut one position deeper has the very same readings from then on. If the pattern recurs arbitrarily late, this propagates to **every fixed depth**. The times at which different positions settle need not coincide.

## 1. Two columns are enough for the proof

Denote the pair sums at indices $j,j+1$ by $q,r$. Write $q'$ for the sum one step later. When $q=9$, the [column equations](../formal/SignalOrbit.lean) force the next gate to agree and $q'=9$. For $q'\ne9$ they imply the following bounds.

| Growth | Carry | Input | Output |
|---|---|---|---|
| 0 | 0 | $q\ge10$ | $2q-20\le q'\le2q-19$ |
| 0 | 1 | $q\le8$ | $2q+1\le q'\le2q+2$ |
| 1 | 1 | $q\le8$ | $q'=q+10$ |

Carry one at time 7 gives $q_7\le9$. Suppose $q_7<9$. Working backwards with these [one-column bounds](../formal/ResetDigit.lean) leaves only

```math
(q_0,\ldots,q_6)=(5,15,10,0,1,s,s+10),\qquad s\in\{3,4\}.
```

[The next column](../formal/ResetSecond.lean) requires $r_1\ge5$, $r_2\ge9$, $r_3=9$, $r_4=18$, then $s=4$ and $r_5\ge16$. Thus $r_6\ge11$ and the last transition gives $q_7=9$, a contradiction. Complementing each digit of a local column interchanges the carry bits, replaces $q$ by $18-q$ and preserves growth. Hence the complemented carry pattern also forces nine.

The conclusion can first take effect at the last reading. Changing just the fourth carry can destroy it. The following are [actual integers](../formal/ResetTight.lean) with growth `10000101`.

| Input | $j$ | Carry | Pair sums at times 0–7 |
|---|---:|---|---|
| `99279990000450020001` | 7 | `10011101` | 5, 15, 10, 0, 1, 4, 14, **9** |
| `906999017001001` | 6 | `10001101` | 7, 17, 15, 10, 0, 1, 11, **2** |

## 2. Two records from 202-digit inputs

Call the 106-step readings at cut 79 of the [first and second inputs](../formal/SignalExamples.lean) $\alpha$ and $\beta$. The [records](../results/decimal_reset.json) differ only at 51 and 104. At offset 48, $\beta$ has the forcing pattern above. At the same place $\alpha$ has the second pattern in the table.

**Every three consecutive records drawn from this pair force at least one more pair sum to become nine.** This is conditional on actual neutral readings with the prescribed growth throughout and $j+14$ or more digits. If $\beta$ occurs, apply Section 1. Otherwise suppose the sum in column $j$ is still different from nine at time 318. Then it avoided nine throughout.

For $\alpha^3$, use time layers 0 through 318. For the first column admit only sums other than nine. On every subsequent column admit all 19 sums. Each edge records the gate to be used for the next column. Keep only paths extending to both endpoints. After each column, one can discard initial or final layers and forget their constraints. This only enlarges the set of possible continuations. [The verifier](../scripts/decimal_reset.py) uses the [same digit equations](decimal-laps.md) as the return bounds, with no identification of the endpoints.

The first five columns use the entire interval. After columns 6 through 13 keep the following inclusive intervals.

```text
[1,315]  [1,305]  [3,292]  [8,270]  [15,252]  [15,252]  [15,242]  [15,242]
```

There are 46,093 surviving vertices across the last set of layers. Column 14 admits no path. This is a finite computation. The conclusion applies to arbitrary continuations outside these fourteen columns. It does not assume either 202-digit input can repeat its record. In fact [neither can at cut 79](decimal-lock.md).

## 3. Infinite consequences and two limits

During any uninterrupted run of $3n$ such records, at time $318n$ the $n$ pairs starting with column $j$ all have sum nine. Each triple adds 126 digits, so the initial room suffices for every application. For arbitrary growth, assume instead that the eight readings recur arbitrarily late at a permanently neutral cut. Apply the same reasoning one position at a time, waiting for sufficient width. [The induction](../formal/ResetPass.lean) needs no bound on the waiting time.

In either case take a period of the eventual [exterior cycle](decimal-lock.md). For each fixed $i\ge j$, the two output digits at depth $i$ eventually equal $9c$ and $9(1-c)$, using the carry at time $t$ for the output at $t+1$. For $i<j$ the digits follow the exterior cycle. So **one period works at every fixed position**. [Lean](../formal/DecimalReset.lean) proves this for recurring eight-row patterns with period at most $19^j$.

Use the notation $H,L,F,V,M,d$ of the exterior calculation at a fixed phase of that cycle. Along this phase,

```math
\frac{x_{t+1}}{10^{w_{t+1}}}\longrightarrow
\frac{H+c}{M}=\frac{F+1}{dM}\quad\text{in }\mathbb R,\qquad
x_{t+1}\longrightarrow L-(1-c)M=V-M\quad\text{in }\mathbb Z_{10}.
```

Indeed any prescribed number of following high digits stabilizes at all zeros or all nines. At the low end the same argument gives eventual equality modulo each power of ten. Here $\mathbb Z_{10}$ denotes the inverse limit of the rings modulo powers of ten. The center keeps moving, so convergence at every fixed depth does not settle whether this happens on any infinite decimal orbit.

## 4. Verification

The two kernels [replayed 3,530 declarations](../results/decimal_reset_lean.json), including the single-pattern theorem, its two examples, the periodicity argument and the six sharp exterior bounds. The fourteen-column test runs in Python. The limit statements and the SAC comparison use the mathematical arguments in these two notes.

```bash
python3 -I -B scripts/decimal_reset.py
python3 -I -B scripts/decimal_reset.py --lean
python3 -B -m unittest tests.test_decimal_reset
```
