# A sharp end-match threshold in base seven

**English** · [简体中文](seven-matches.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Fix $1\le p\le42$ and $d\ge3161$. Use ordinary reverse-and-add $T_7$, continuing even after a palindrome. Some positive integer and its image after $p$ steps have the same first $d$ and last $d$ digits **if and only if** $p$ is a multiple of **2 or 3**. The same answer holds for the weaker test of the $d$ sums of opposite pairs. The pairs must be disjoint.

The bound is sharp. This is a theorem using finite computations. The [separate exclusion for growing words](seven-returns.md) applies even to the periods that pass the end test. Neither result decides the existence of a base-seven Lychrel number.

## 1. The last exception

Start with the [6,365 digits](../results/seven_3160.txt). The first 41 additions increase the width to 6,380. Only the central 45 digits need to be replaced. The two ends agree to exactly 3,160 places each. Counting from the outside, the next pair changes from $(6,2)$ to $(4,0)$ and its sum from 8 to 4.

```math
T_7^{41}([A M B]_7)=[A N B]_7,\qquad
|A|=|B|=3160,\quad |M|=45,\quad |N|=60.
```

[Lean checks](../formal/SevenRecord.lean) the exact 41-step value and the two disjoint common words. [Python](../scripts/seven_record.py) also checks the first differing pair by ordinary integer addition.

## 2. Why every multiple works

For three steps use the [shrinking run](end-recurrence.md). For two steps, put an arbitrary middle $Z$ in the first of these rows. Each pair of parentheses encloses a six-digit block.

```math
\begin{aligned}
F_0(k,Z)&=1\,(436230)^k Z (502164)^k\,4,\\
F_1(k,Z)&=6\,(230436)^k Z (535131)^k\,5 .
\end{aligned}
```

From $F_i(k+1,Z)$ one addition gives $F_{1-i}(k,Z')$ for some word $Z'$. To check this, keep $k$ copies on each side and put the remaining two blocks into the middle. The [outer equations](../formal/EndPattern.lean) give the two possible triples of width gain, high offset and low carry as $(0,-1,0)$ and $(1,4,1)$. The reserved blocks make the new middle fit for every $Z$. Thus $F_0(k+2n,Z)$ keeps at least $1+6k$ digits on either side at all even steps through $2n$.

Both constructions are [formally checked](../formal/ReturnFrames.lean). The number of rounds is arbitrary but finite, with an input chosen for that horizon.

## 3. Ruling out one more pair

It remains to study periods coprime to 6. For $p=1$, write $s$ for the first sum. Without growth it at least doubles. With growth the next sum is $1+(s\bmod7)$, different from $s$. For the remaining periods the [endpoint bounds](universal-exterior-growth.md) imply $2g\le p\le3g$ for $g$ overflows. A return of the first sum alone is enough for these bounds.

Generate schedules up to cyclic rotation. For the **2,544,173** schedules in the 49 remaining period and growth pairs, the [forward search](../scripts/seven_exterior.cpp) and the [backward search](../scripts/audit_seven_ends.cpp) solve the temporal columns in opposite directions. Their common equations are given in the [paired graph proof](paired-periods.md). The second search starts from actual end digits and never merges equal interior states. It is independent of the first search's rotation and complement reductions.

A path encodes the simultaneous sums, one layer per opposite pair. A new cut may be dropped if even a further row with its temporal ends left open is impossible. Any genuine $D$-pair match therefore leaves at least $D-1$ layers. Both computations exhaust all paths. Only one schedule gets beyond 1,496 retained layers. A 1 denotes growth.

```text
00010100010100010100010110001010010100101
```

For this schedule, both searches finish at layer 3,160. Expanding the last retained layer once **without** lookahead gives exactly the same [600 cuts](../results/seven_exterior.json). These are the only candidates for a match of 3,161 pairs. It remains to exclude all possible middle lengths.

Try all 41 choices of starting phase at each cut. For an empty middle or a single digit, update the remaining value by the following equation, testing the new width at every addition.

```math
[N]=[M]+[M^*]+a\,7^{|M|}+d,\qquad |N|=|M|+g_i.
```

Here $M^*$ uses fixed-width reversal, $a,d$ are the cut offsets and $g_i$ is the overflow bit. A longer middle has a further pair. Remove it by solving the same column equations **without** imposing any return of its sum. The [Python check](../scripts/seven_exterior.py) counts 24,600 choices at the initial cuts, 636 continuations by one extra pair and zero continuations by two. No empty or one-digit middle fits anywhere. Every finite middle would have to reach one of those cases. Thus 3,161 is impossible.

## 4. Reproduce the result

The first three commands check the saved inputs and arithmetic. The last command performs the full native computation, including the periods used in the [growing-word exclusion](seven-returns.md). It can take much longer. The cache is optional.

```sh
python3 -B -I scripts/seven_record.py --lean
python3 -B -I scripts/return_frames.py --lean
python3 -B -I scripts/seven_exterior.py
xmake build seven_exterior
xmake build audit_seven_ends
python3 -B -I scripts/seven_exterior.py --search --threads 8 --cache build/seven
```
