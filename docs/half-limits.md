# A shorter decision time for the binary minimum-growth phase

**English** · [简体中文](half-limits.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Start with any $D$-bit integer, $D\ge4$. Group additions into successive pairs starting at time zero. A pair succeeds if the width stays the same on its first step and increases by one on its second. How many successful pairs guarantee that this continues forever?

At 44 bits **292,133 pairs suffice**, down from 4,398,046,511,109. For arbitrary $D$ the new sufficient time is $O(1.306205^D)$. These are worst-case guarantees. For comparison, the [exhaustive 44-bit data](binary-rate.md) give a longest finite wait of just 37 successful pairs.

## 1. When to stop

Write $n=\lfloor (D-4)/2\rfloor$ and let $A_0(n)$ be the integer defined below. Success of the first $2A_0(n)+5$ pairs is equivalent to success forever, hence proves the starting integer avoids every palindrome including time zero. Failure rules out this starting phase only.

One can also stop as soon as the [four-step test](binary-rate.md) succeeds after a prefix of successful pairs. Infinite success guarantees such a test at time $4i$ for some $0\le i\le A_0(n)$.

| Bits | Root budget | Sufficient pairs | Previous bound |
|---:|---:|---:|---:|
| 8 | 5 | 15 | 69 |
| 16 | 80 | 165 | 16,389 |
| 24 | 696 | 1,397 | 4,194,309 |
| 32 | 5,918 | 11,841 | 1,073,741,829 |
| 44 | 146,064 | 292,133 | 4,398,046,511,109 |
| 64 | 30,534,121 | 61,068,247 | 4,611,686,018,427,387,909 |

## 2. Compare words of the same length

Use the [middle map](half-cycles.md) $G$ and padding $E(x)=1x0$. Three successful pairs force the form `10 x 00` at the first pair. Write $f_j$ for the middle at pair $j$. Then $f_{j+1}=G(f_j)$ when the required frames exist. Padding commutes with $G$ in both directions.

Set $N=A_0(n)$. The first $2N+5$ pairs give $2N+2$ transitions of $G$. By the stripped length bound, removing all available pads from $f_{2i}$ leaves at most $D-2$ bits for $0\le i\le N$. Since $f_{2i}$ has $D-4+2i$ bits, the following aligned words $X_i$ exist.

```math
E^i(X_i)=E(f_{2i}),\qquad |X_i|=D-2,\qquad G^2(X_i)=E(X_{i+1})\quad(i<N).
```

If two consecutive $X_i$ have identical opposite sums, then their first images under $G$ agree. So $G^2(X_{i+1})=E(X_{i+1})$. Removing or adding the compensating pads gives the four-step test for the original sample at time $4(i+1)$.

## 3. Count changes with an integer order

The [71 carry panels](../scripts/half_panels.py) read opposite pairs from the ends. Each lifted vertex stores a name and one opposite sum. Its edges describe a possible change across a transition $G^2(X)=E(Y)$. Collapse strongly connected components. Between distinct components the edges form a directed acyclic graph. Within one component, the child panel reads the next pair and its names recover both the old name and the sum.

At depth zero only the center remains. $A_k(0)$ is one plus the longest chain of strict terminal changes in panel $k$, with minimum one. For depth $n+1$, give a component without an internal edge cost one. Give each other component the cost $A_j(n)$ of its child panel $j$. Set $A_k(n+1)$ to the largest sum along a path of components, again with minimum one.

Assign each component an interval of this length. Start the interval just after the largest end among its predecessors, or at zero when it has none. Inside that interval use the child order. By induction the number increases strictly whenever the name or any opposite sum changes. At the root only $N$ values are available for $N+1$ aligned samples. Some adjacent samples therefore have equal sums.

## 4. A uniform growth bound

For all 71 entries at depths 34 and 35 the [integer comparison](../formal/HalfRatio.lean) gives $100000 A_k(35)\le170617 A_k(34)$. Sums and maxima preserve this inequality from one depth to the next, as does the constant cost one. Thus for every $j\ge0$,

```math
A_0(34+j)\,100000^j\le 258742030\cdot170617^j.
```

The displayed asymptotic estimate follows from $1.306205^2>1.70617$. The [finite data](../results/half_limits.json) include both comparison vectors. Python evaluates the 840 path lists and checks them against longest paths on the component graphs. [Lean and Nanoda](../results/half_limits_lean.json) check the universal [ordering](../formal/HalfOrder.lean) and [time bound](../formal/HalfLimit.lean).

```sh
python3 scripts/half_limits.py --lean
```
