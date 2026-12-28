# How long can decimal ends repeat every eleven steps?

**English** · [简体中文](decimal-lifetime.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** The [eleven-step construction](end-recurrence.md) can repeat for any prescribed number of rounds. Can one decimal integer keep doing it forever? **No**, even if we watch only the sums of the outermost 58 opposite pairs. In fact we can bound the number of rounds by counting the digits we leave unwatched.

The [extension to 54 pairs](decimal-watch.md) gives all sharp constants below 58 down to that depth, including an exceptional 14-round match at 139 digits.

A [fourth return](decimal-neutral.md) at spacing eleven requires a middle of at least 25 digits at every depth from 58. The same calculation gives the exact three- and four-round minima at spacing twelve for the neutral exterior.

The [last four returns](decimal-terminal.md) constrain all earlier ones. At spacing eleven and depth at least 58, $R\ge4$ implies $r\ge4R+9$, with equality possible only at $R=4$.

## 1. How long can the ends agree?

Let $T$ add the decimal reversal, continuing through palindromes. Write the initial positive integer as $P X Q$, where both ends have length $d$ and the middle $X$ has length $r$. At each of the times $p,2p,\ldots,Rp$ require the same first and last $d$ digits as at time zero. A weaker test keeps only the $d$ opposite sums, in order from the outside. The comparison depth stays fixed as the number grows. Everything between the ends may change.

**Spacing eleven.** For $d\ge58$ both tests imply

```math
4R\le r+2,\qquad R\ge3\ \Longrightarrow\ 4R+3\le r .
```

The cutoff is exact. At $d=57$ the [115-digit example](../formal/DecimalTightExamples.lean) `seed57` has $r=1$ and returns once. The coefficient 4 is optimal too. For any fixed $d\ge58$, take $A_{10}(d-29,4R)$ from the construction above. It has $r=4R+58$ and returns at least $R$ times without a palindrome. The bound applies again from any later starting point, ruling out an eventual run of infinitely many consecutive successes.

**Spacing twelve.** For $d\ge71$ we first restrict to the neutral exterior defined in Section 3. It gives $R\le r-1$ for $R\ge1$. The other exterior has a repeating nine-pair pattern. In particular the [infinite families that repeat both halves](decimal-halves.md) use that other exterior. The bound here does not apply to it.

These are statements about a finite observation at regular intervals. Neither a long match nor its eventual failure decides whether 196 ever reaches a palindrome.

## 2. The shortest middles

Fix any $d$ in the stated range. The least initial $r$ is the same for both tests. The last column counts **integers with literal digit matches** for this one $d$. If we only test sums, there can be additional ways to split the pairs in the initial ends.

| Spacing and exterior | Rounds | Least middle width | Rows | Integers |
|---|---:|---:|---:|---:|
| 11, all | 1 | 2 | 1 | 3 |
| 11, all | 2 | 6 | 3 | 520 |
| 11, all | 3 | 15 | 38 | 3,919,455 |
| 12, neutral | 1 | 2 | 1 | 7 |
| 12, neutral | 2 | 7 | 1 | 180 |

Here is the first row in full. Concatenate the five pieces below, repeating a digit as indicated. Use any of `02`, `11` or `20` for $X$. All three give the same first image and the ends reappear at step 11.

```math
\begin{aligned}
P&=54002320174956221082738789999\,9^{d-29},\\
Q&=0^{d-29}\,00008782828111265047201231034,\\
x&=P X Q .
\end{aligned}
```

In the [data](../results/decimal_lifetime.json), use the phase in each `shortest` row to select `neutral_frames`. A frame $(H,u,v,L)$ gives $P=H u^{d-h}$ and $Q=v^{d-h}L$, with $h$ the length of $H$. The original outer digits must equal those output by the last step of the round. For the middle, keep the indicated center if present and split each sum $q$ into two digits. Each pair contributes $\min(q+1,19-q)$ choices independently. At two rounds of eleven, the sum lists $(11,10,3)$, $(3,1,7)$ and $(3,5,12)$ give $288+64+168=520$ starts.

## 3. Why the exterior stays fixed

At one step let $e$ be the width increase, either zero or one. For the remaining $w$ digits $X$, allow leading zeros and let $S(X)$ be the sum of the word and its fixed-width reversal, as integers. After removing some outer pairs, the next word $Y$ has width $w+e$ and value $S(X)+\alpha 10^w+\beta$. Initially both offsets vanish. For a pair of sum $q$ producing high digit $y$ and low digit $x$, the new offsets are

```math
A=q+10\alpha-10^e y,\qquad 10B=q+\beta-x,\qquad
-1\le A<10^e,\quad 0\le B\le1 .
```

The next sum is $x+y$. Require $y>0$ on the outermost pair. Close only the sums in time after $p$ steps. This gives the [exterior graph](paired-periods.md), one edge per pair read inwards. Two adjacent cuts determine the labels uniquely. With offsets fixed, increasing the starting sum by a positive amount increases the next one by a strictly larger amount, inconsistent with closure.

With no growth the positive first sum increases at least twofold at every step. Otherwise start just after a growth step, when the first sum is at most ten. Enumerate all closed first-pair walks up to rotation. Remove sinks iteratively to find how far each branch can go. The [checker](../scripts/decimal_lifetime.py) finds the following data. A neutral cut has $\alpha=10^e c-1$, $\beta=c$ at each phase for one bit $c$.

| $p$ | Schedules | Depth forcing the listed prefixes | Prefix length | Growth bits $e$ | Neutral bits $c$ |
|---:|---:|---:|---:|---|---|
| 11 | 14 | 59 | 29 | `00001110001` | `00111010011` |
| 12 | 22 | 71 | 53 | `000100010001` | `001010110101` |

At eleven there is one surviving path to the prefix length. At twelve there are six, three neutral and three with a nine-pair cycle. Read the starting sums in all phases. There are 11 and 24 distinct prefixes respectively. In the second case exactly 12 are neutral. Each neutral prefix fixes the phase, indexing the two bit strings from zero. Thus the next round must use the same phase and type. These tests also specify which twelve-step inputs the theorem covers. Compare the first 53 sums with the 12 frames in the data.

The neutral cut repeats with sum nine at every phase. There is one other outgoing edge. All its sums differ from nine and it has no successor, so it could only occur on the last watched pair. If used it would have to recur every round. For $r\ge2$ test the next pair with **no** requirement of closure. Start with all 19 sums at all phases and propagate all allowed one-step moves. The longest path has 18 steps at eleven and 14 at twelve, too short for two rounds. For $r\le2$ directly try all sums on the last watched pair and all $10^r$ middles. Only the neutral pair can return.

At exactly 58 pairs and spacing eleven, a third path appears alongside the two just described. The three paths in all rotations have 33 distinct starting words of sums. Direct calculation excludes the extra path for $r\le2$, and the next free pair lasts at most 12 steps. This leaves only the harmless case $R=1$, $r\ge3$ outside the neutral calculation.

## 4. The part that still changes

At a neutral cut set $Z=S(X)-(10^w-1)$. The required output value is

```math
Z-1+c(10^{w+e}+1).
```

This fits exactly when $Z>0$ for $c=0$, or $Z<0$ for $c=1$. Wrapping another pair of sum nine around the input multiplies $Z$ by ten and wraps the digits $9c$ and $9(1-c)$ around the output. Strip all such outer pairs at every step. Their contributions stay neutral forever. Call the remaining length $m$. The empty core has $Z=0$ and cannot move.

Complementing every digit to nine negates $Z$ and swaps the two carry choices, complementing the output too. Complement whenever the current $c=1$. In this normalization, a successful step requires the first sum to be at least ten. The first non-nine sum determines the sign by place value. At an odd center use twice its digit.

Let $L$ count successful individual additions, starting with reduced width $m$. At eleven, count a deviation at each successful phase-zero step where the input core has fewer than 16 digits or its first eight sums differ from

```math
(14,14,9,9,4,12,14,13).
```

Call this count $D$. When the eight sums agree the next sums begin with $(9,9,9,9,10,5,10,7+h)$ for a carry $h$ of zero or one. Exactly four pairs disappear. The verified bounds, uniform in the starting phase, are

```math
\begin{aligned}
p=11:\quad 4L&\le11m+27,\\
4L&\le11\max(m,14)-23,\\
4L+11D&\le11\max(m,14)+32,\\
p=12:\quad L&\le12\max(m,1)-3,\\
L&\le12\max(m,4)-25 .
\end{aligned}
```

Use $L=pR$ and $m\le r$. With eleven-step spacing, three rounds force $m\ge15$. The weighted bound then implies **$4R+D\le r+2$**. In particular, if $r\le4R+58$ then at most 60 phase-zero steps deviate, however many rounds there are. In the twelve-step neutral case, two rounds force $m\ge5$, so $r\ge R+3$ for $R\ge2$.

## 5. Checking all unknown digits at once

For each phase a prefix tree reads the normalized sums inwards. At an internal node with $k$ pairs allow the word to end at $2k$ or $2k+1$ digits. Run these short cases directly, trying every permitted center digit. Otherwise branch on every next sum from 0 to 18, restricted to 10 through 18 at the root. The [partition file](../results/decimal_lifetime.txt) lists the maximal prefixes that need splitting, with `A` through `I` encoding 10 through 18.

At a leaf of depth $k$, we know $k$ low digits of the image, adding from the outside with carry zero. On the high side try both entering carries at the inner boundary and work outwards. Discard the mandatory overflow, prefix a zero when $e=1$, then take $k$ output sums. Complement the sums to 18 if the carry bit changes between phases. Remove the first $a$ sums equal to nine and set $\ell=2a-e$. The new core width $m'$ satisfies $m'+\ell\le m$, even if all visible sums disappeared. A new first sum below nine precludes another step. Otherwise follow the remaining sums to a leaf or to the last known letter. An internal node covers all further extensions.

Charge $b=4$ or $1$ for each successful addition at spacing eleven or twelve respectively. In the weighted check also charge 11 for a deviation. If a leaf sees too few pairs to decide, charge the extra 11 anyway at phase zero. For every node $v$ and $0\le u\le26$ the score $V(v,u)$ bounds the total remaining charge minus $p\max(m,u)$. An internal node takes the maximum over its children and short cases. At a leaf set $h=\max(u,2k)$ and let $f$ be its one-step charge. Check both stopping and every possible continuation to $z$.

```math
\begin{aligned}
V(v,u)&\ge f-ph,\\
V(v,u)&\ge f-p\ell+V(z,\min(26,h-\ell)).
\end{aligned}
```

Induction on the length of a finite run now suffices, since

```math
\max(m',\min(26,h-\ell))+\ell\le\max(m,u).
```

The number 26 bounds only the auxiliary parameter. There is no limit on $m$ or on the number of rounds. Take the maximum over phase roots at $u=0,14$ for eleven and $u=1,4$ for twelve. To check attainment at the least possible widths, enumerate the initial sums and center. Discard a prefix only when the certified bounds, possibly applied after several steps with both carries, rule out the required score. Splits of the same sums cannot affect the next image.

## 6. Reproduction and scope

```sh
xmake -b decimal_lifetime
python3 -I -B scripts/decimal_lifetime.py --keep build/lifetime
python3 -I -B scripts/decimal_lifetime.py --read build/lifetime --lean
python3 -B -m unittest tests.test_decimal_lifetime
```

The [C++ solver](../scripts/decimal_lifetime.cpp) uses digit columns. Python uses integer blocks, checks every inequality and independently enumerates the shortest cases. The second Python command reads the retained tables without invoking C++. Omit `--lean` for a numerical replay only.

| Spacing | Leaves | Internal nodes | Short cases | Distinct transitions per check |
|---:|---:|---:|---:|---:|
| 11 | 125,613 | 6,984 | 76,769 | 196,624 |
| 12 | 4,950 | 281 | 3,031 | 8,267 |

The Lean proofs cover the [general return criterion](../formal/DecimalLifetime.lean), [exterior identities](../formal/DecimalOrbitFrames.lean), [all displayed families and the depth-57 counterexample](../formal/DecimalTightExamples.lean), and the [arithmetic and score induction](../formal/DecimalDescent.lean). In particular each listed family avoids palindromes throughout the certified interval, including the input. See the [two-checker replay](../results/decimal_lifetime_lean.json). Completeness of the exterior search, evaluation of the score tables and the exhaustive counts are computer-assisted parts checked outside Lean.
