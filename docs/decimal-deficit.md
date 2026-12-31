# Decimal growth within one step of the half-rate bound

**English** · [简体中文](decimal-deficit.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** On a decimal reverse-and-add orbit, write 1 when the width increases and 0 otherwise. Suppose these bits repeat from some point on. In a block of $p>0$ steps let $g$ be the number of ones. The **deficit** $p-2g$ counts how many more zeroes than ones occur in the block. We do not require $p$ to be the least period.

**For periods of any length, a deficit of zero or one forces a tail without palindromes.** This implication does not provide a starting integer with such a growth record. In particular it leaves 196 open.

| Deficit | Possible block up to rotation | First output guaranteed safe from then on |
|---:|---|---:|
| 0 | Repetitions of `01` | 1 |
| 1 | `0000111`, `001010101`, `00010010111` | 119 |

Count outputs from the start of the periodic part. For deficit one this makes its term at time 118 a Lychrel number under the [positive-step convention](positive-steps.md) and the term at time 119 one under both conventions. The patterns in the table are necessary conditions.

## 1. Count the deficit on an actual orbit

Write $x_{j+1}=x_j+\mathrm{rev}(x_j)$ for ordinary decimal reversal, $G_j$ for the width change and $A_j$ for the sum of the first and last digits. For a one-digit number use the digit twice. Continue at every palindrome. The following potential has just 18 entries.

```math
(P(1),\ldots,P(18))=(0,0,0,1,0,1,1,1,2,1,1,1,2,1,2,2,2,3).
```

Define a binary payment at each step. Its sum telescopes, with $g$ now counting the gains on the displayed interval.

```math
\begin{aligned}
z_j &= 1-2G_j+P(A_j)-P(A_{j+1}),\\
\sum_{j=0}^{p-1} z_j &= p-2g+P(A_0)-P(A_p).
\end{aligned}
```

The [one-column equations](../formal/DeficitCost.lean) give $z_j=1$ exactly on the six transitions below. [Nine growth bits](decimal-gauge.md) determine the initial sum. On a periodic tail $A_p=A_0$, so the deficit is exactly the number of payments in each turn. In particular it cannot be negative.

```math
1\to2,\quad 1\to3,\quad 2\to5,\quad 4\to8,\quad 6\to12,\quad 7\to14 .
```

## 2. Two sharp tests on twelve steps

If $z_0=\cdots=z_{11}=0$, then $A_0$ is 8 or 17, $G_0+G_1=1$ and **the first output cannot be a palindrome**. These statements apply at every position, without any periodicity.

* For `300169` the outer sum is 12 and the first payment is on addition 12.
* For `8300` the first output is `8338` and again the first payment is on addition 12.

The [rank proof](../formal/DeficitRank.lean) uses the first two sums of opposed digits. Away from 8 and 17 every zero-payment transition stays away and strictly decreases a nonnegative integer rank at most 12. A third pair rules out the last possible twelve-step branches. The third pair also resolves the palindrome case. If the first output is a palindrome, its outer sum is twice its last digit, forcing 16 here. Its next two sums must be even. [None of these triples](../formal/DeficitVisit.lean) admits the remaining eleven free steps.

Zero deficit on a repeating tail therefore gives alternation and excludes the very first and every later output. Lean proves this implication without any external graph calculation.

## 3. What one payment forces

Read $n$ consecutive growth bits with period $p$. This means that bits at distance $p$ agree whenever both are present. Suppose $p\ge 13$, $p-2g=1$ on the first turn and $n\ge 2p+8$. Then **there is just one possible block up to rotation**, a single zero followed by $(p-1)/2$ copies of `01`.

1. The nine-bit decoder gives $A_i=A_{i+p}$ for $0\le i<p$. The payments agree across the turns far enough to rotate the start to the unique payment.
2. The next twelve additions have no payment. Only $4\to8$ on the list ends at 8 or 17.
3. The set $\{1,9,10,18\}$ cannot be left without a different payment. Returning to 4 excludes this set. Starting at 4, the remaining sums stay in $\{4,6,7,8,13,15,16,17\}$. Their tens digits give the growth bits. Consecutive bits sum to one except at the payment, which gives `00`.

The [finite argument](../formal/DeficitFinite.lean) includes the last bit of one turn and the first of the next. It allows the inner digits to change on each turn.

## 4. Excluding all larger periods

**If $p\ge13$ and $n\ge\max(981,2p+121)$, the deficit cannot equal one.** No optimality is claimed for the length.

* For the 54 odd periods from 13 through 119, the [window data](../results/decimal_deficit_windows.json) give a left margin $a$, right margin $b$, first empty layer and any changes of interval. Count offsets from the first of the two adjacent zeroes. After discarding at most $p-1$ bits for rotation, center the window at $p\lceil a/p\rceil$. Thus $p\lceil a/p\rceil+b+p$ bits suffice. The maximum is 981, at period 21. Its 955-bit window has no path at the 34th digit pair.
* For every odd $p\ge121$, take the next double zero after rotation. The 242 bits from offset $-120$ through $121$ around it are always the same. This single window empties at pair 13. The last entry of the data uses 121 just to encode these bits.

```text
(01)^60  0  (01)^60  0
```

* For $p\le12$, a block of deficit one is primitive since repetition would multiply the deficit. The [355-step test](decimal-periods.md) leaves only the three blocks in the table and excludes every phase of each for the 119th output.

## 5. A restriction without periodicity

A positive payment following 120 free steps requires another payment in the next 131 steps. Otherwise its transition is $4\to8$ and the twelve-step rule forces alternation to its right. The same argument with the trapped set forces alternation to its left, giving exactly the excluded 242 bits.

Combine this with the first-output test. **A palindrome at the 121st output forces at least two payments during 263 additions.** One lies between additions 121 and 132. If every 132 consecutive additions from some point on contain at most one payment, its term after 120 steps is Lychrel in the positive-step convention. [Both deductions](../formal/DeficitNeighbour.lean) use the single finite-window assumption `NoBreak`.

## 6. A dichotomy for every positive start

Write $g(t)$ for the cumulative gain at step $t$, and $D(t)=t-2g(t)$. There is **no periodicity hypothesis** in the following [equivalence](../formal/DeficitLimit.lean).

* There is a fixed constant $K$ with $D(t)\le K$ at arbitrarily late times.
* From some time on, the growth bits alternate.

The balance gives $\sum_{j<t}z_j=D(t)+P(A_0)-P(A_t)$. The left side is a nondecreasing integer. A bound along an unbounded sequence of times bounds it everywhere. After its final increase, or from the start if there are none, every twelve-step segment is free. The two local rules force alternation and exclude every later palindromic output. Conversely, each further pair of steps in an alternating tail gives one extra digit, so the deficit repeats every two steps.

Thus either $D(t)\to+\infty$ or the growth bits eventually alternate. In the alternating case an iterate satisfies the positive-time definition of a Lychrel number and the next one also satisfies the strict definition. The divergent case leaves eventual palindrome avoidance open. A growth rate tending to one half alone allows unbounded sublinear deficits.

## 7. Scope and replay

Lean checks the balance, the sharp local tests, the zero-deficit implication, the single-payment shape and the reduction to the common window. [The final transfer](../formal/DecimalDeficit.lean) explicitly assumes `ShortCheck`, `MiddleCheck` and `NoBreak`. The native programs verify these finite inputs by independent signed-offset and ordinary-carry computations. They agree on the number of surviving vertices after each layer. The graph computations themselves are outside Lean.

[Python verifier](../scripts/decimal_deficit.py) · [finite checks](../results/decimal_deficit.json) · [Lean replay](../results/decimal_deficit_lean.json)

```sh
xmake -b decimal_exclusion
xmake -b audit_decimal_periods
python3 -I -B scripts/decimal_deficit.py
python3 -I -B scripts/decimal_deficit.py --windows --threads 3
python3 -I -B scripts/decimal_deficit.py --lean
```
