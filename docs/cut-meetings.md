# When do two moving-cut trajectories first meet?

**English** · [简体中文](cut-meetings.zh-CN.md) · [Topic index](topics.md)

Use the [moving-cut family](power-cuts.md) in a fixed base $b=2^r$. Each round takes $R=r+1$ additions and increases the width by one. The inputs here are valid chunk vectors $a=(a_1,\ldots,a_{2s})$.

## 1. An exact test with arbitrary offsets

The **label** is the ordered list $L(a)=(w_2,\ldots,w_s)$, where $w_i=a_i+a_{2s+1-i}$. Drop the outer pair. A two-chunk seed has the empty label. Two trajectories intersect at some pair of times **if and only if the labels agree**, including order and length.

Suppose the labels agree. Let $D,E$ be the initial widths and $h_i,k_i$ the heights from each seed. Only $1\le i\le s$ are needed. Put $P_i=D+h_i-1$ and $Q_i=E+k_i-1$. Then the first common value occurs at width

```math
F=\max\left(\lbrace D,E\rbrace\ \cup\
  \lbrace\max(P_i,Q_i):P_i\ne Q_i\rbrace\right).
```

The two step counts are $R(F-D)$ and $R(F-E)$. There is no earlier coincidence inside a round. For example, $(3,4,3,4)$ and $(4,3,4,4)$ have label $(7)$ and first meet at width 15, after one round and zero rounds. The width-14 vector $(7,7)$ never meets either.

## 2. Why the test works

The first two digits at round boundaries are 1 and 0. At other phases they are two copies of the same power of two, distinct for different phases. Thus equal values force equal phases and equal widths. If they agree inside a round they also agree at the next boundary.

At a boundary one recovers the entire chunk vector. From each end read the alternating maximal-digit and zero runs. Their first lengths give the outer gap and height. Remove those prefixes and continue, complementing as needed. [CutDecode.lean](../formal/CutDecode.lean) proves this works even in binary. Because all inner $w_i$ persist, a meeting requires identical labels.

At a common width the outer pair is determined by the width minus the sum of the label. Starting at height 1, every $w_i=6+2g_{i-1}+h_{i-1}+h_i$ determines the parity of the next height. Two different strips with equal labels can then differ first at a pair with different heights. The larger height is at least 2 and has the shorter preceding gap. Its mark starts with a nonzero digit while the other word is still in a zero gap, or both digits are complemented. Thus the two words cannot already coincide at an interior phase.

For a fixed height, each round sends $h$ to $|h-1|$. At width $N\ge D$ it is $P_i+1-N$ as long as that is nonnegative, and then alternates between 0 and 1. Its parity is fixed by the common width and label. If $P_i=Q_i$ the values agree from the first comparable width. If the two constants differ, the larger height is at least 2 up to the round before width $\max(P_i,Q_i)$ and the smaller one is strictly below it. From that width on, both are in the same alternating phase. Taking the maximum over all coordinates proves the formula.

## 3. Sharp delay at equal widths

For equal initial widths $D\ge9$, any eventual meeting takes at most $D-8$ rounds. Each height is at most $D-7$ by the pair-width formula. Equality is attained by the two width vectors

```math
(D-4,4),\qquad(D-5,5).
```

At $D=1000$ in base 16 this is exactly 4,960 additions. [CutMeeting.lean](../formal/CutMeeting.lean) proves equality at arbitrary step pairs and the exact delay after alignment. [CutImages.lean](../formal/CutImages.lean) proves the sharp bound and gives unique representatives for [all intermediate counts](cut-counts.md).
