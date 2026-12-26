# Eight-step decimal returns and the 560 possible insertions

**English** · [简体中文](decimal-insertions.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** How many times can both halves of a number reappear, checking every eight reverse-and-add steps? There are sharp bounds, even if we check only the sums of opposite digits.

| Original width | Longest run | First width attaining it | Attained at every width of this parity from |
|---|---:|---:|---:|
| even | **10** | 16 | 256 |
| odd | **18** | 69 | 235 |

Take at least two digits. Compare the first and last $d$ digits, where $d$ is half the original width rounded down. Ignore the original central digit in odd widths. Count the consecutive successes at times $8,16,24,\ldots$ before the first failure. Both outside words are fixed once, at time zero. Continue the arithmetic even after a palindrome.

The smallest even-width example attaining the digit bound is `1771317979703177`. At step 80 the spaces mark the same two halves. They fail at step 88.

```text
17713179 7310551036493926748988946728404640046113 79703177
```

The least odd-width example is the following. Its center starts as a single 6.

```text
977272135692441028630588492327209665802833184886125930144186532273768
```

[Lean](../formal/DecimalInsertions.lean) proves every required digit match for these two examples and excludes palindromes at every step through 80 and 144 respectively, including step zero. [Two kernels replay the proofs](../results/decimal_insertions_lean.json). Optimality and the all-width statements below use finite enumeration. No conclusion about eventual palindromes follows.

## 1. Insert four digits in the exact center

Write $T$ for decimal reverse-and-add. For fixed $d$, consider the relation on digit strings $U,V$ defined by

```math
T^8(HUL)=HVL,\qquad |H|=|L|=d,\qquad |V|=|U|+4.
```

Here $H,L$ can be chosen freely with the first digit of $H$ nonzero. Zeros in the middle have their full width. For **empty** $U$, the set of possible $V$ has been determined exactly.

- There are **560** possible four-digit strings at **every even input width from 386 on**. At 384 digits exactly `4674` is missing. The list includes `0000`. Every insertion is divisible by 3, since $T^8(x)\equiv 2^8x\pmod 9$ and $10^4\equiv1\pmod 9$.
- At 400 digits exactly **141,181** inputs qualify. The largest count for a single insertion is 2,466 for `3333`. Only two inputs insert `0060`. The [table](../results/decimal_insertions.tsv) gives every count, split by whether the first step keeps the width (O) or adds one (H). The two columns for sums allow any initial split of each opposite sum, keeping the first digit positive.

**Uniform stabilization.** Allow $U$ to have any length. The entire relation is identical at every $d\ge194$. This threshold is sharp. The replacement `0` → `40314` is possible at depth 194 and impossible at depth 193. There is no restriction on $U$ fixed in advance.

## 2. The exact middle test

Use the [exterior graph](paired-periods.md) with no pruning. Its path chooses one pair of digits in each of eight phases per layer. The pairs are in input phase order, so the phase-zero pair is the one produced by the eighth step. Write $g_i$ for the width increments. At a cut, write $(a_i,c_i)$ for the signed high offset and low carry. Start with $z_0=[U]$, $m_0=|U|$. A star reverses the digits **at the stated width**, giving zero at width zero.

```math
m_{i+1}=m_i+g_i,\qquad z_{i+1}=z_i+z_i^*+a_i10^{m_i}+c_i,\qquad
0\le z_{i+1}<10^{m_{i+1}}.
```

The eight range tests and the final string determine acceptance. Expanding the peeled columns gives the full addition identities. Conversely, actual additions determine every intermediate pair and cut uniquely. Thus each accepted path counts one input in the digit version. For a sum $q$ use weight $\min(q+1,19-q)$, reduced by one at the outermost layer when $q\le9$. This counts every initial splitting once, because the first image depends only on the sums and the middle.

There are five endpoint schedules up to rotation. Only `01010101`, with its two possible time origins, extends beyond 12 pairs. In particular it is the only schedule with four increments. In the unrotated graph form the sets $S_0=\lbrace\text{root}\rbrace$ and $S_{d+1}$ of all successors of $S_d$. At depths 192 through 196 their sizes are

```math
21308,\quad21304,\quad21316,\quad21324,\quad21324.
```

Direct set comparison gives $S_{194}\subset S_{195}=S_{196}$, so every later set agrees. The eight extra vertices admit **no** finite middle in either orientation. Peel new pairs without requiring temporal closure on those inner pairs. Take the entire reachable set under these open moves. In 13 of the 16 cases it has size one. The other sizes are 49, 67 and 117. No reachable state accepts an empty or single-digit middle. Any legal word of length at least two could be peeled until one of those endings occurred. This proves the uniform bound. For the empty word, simply compare the output sets at 192, 193, 194 and 195.

The stable set is also exactly the set of descendants of the 1,056-state component in the [growth calculation](decimal-streams.md). For **every** attainable stable replacement, its number of literal inputs at depth $d$ is $\Theta(\lambda^d)$. In either admissible orientation the sum version has order $\Theta(\beta_i^d)$. Indeed all vertices of the main component have positive counts by depth 195. A positive left eigenvector gives a lower bound at each such vertex at all later depths, followed by a fixed path to an accepting cut. All other components grow strictly more slowly.

## 3. Why consecutive returns must stop

Do **not** fix a path, cut or time schedule across rounds. For each word of outside labels keep the set of **all** compatible (schedule, cut) pairs. Start with every schedule at its root, and group successors by either the phase-zero digit pair or its sum. These deterministic graphs have 43,099 and 40,250 vertices respectively, including the root. Different depths reaching the same subset have exactly the same future middle test.

Try the empty word or each of the ten single digits at each non-root vertex. Each success replaces the current word by the computed middle and leaves the subset unchanged. At most one choice can succeed because the outside labels and the middle determine the first image and hence the next eight additions. Four cases with empty initial word survive ten rounds. Two single-digit cases survive eighteen. None survives the next round. In particular this argument does not assume the width increments are the same at every return.

Take the maximum over the vertices reachable at each depth. For both graphs the complete sets at 195 and 196 agree. The [depth tables](../results/decimal_insertions.json) include all earlier maxima, including 8 rounds at depth 127 for even widths and 15 at depth 116 for odd widths. At the first depth attaining each global maximum, keep the least outside pair of strings per vertex in lexicographic order. All possible inner continuations depend only on that vertex, so this also gives the least input.

## 4. Reproduce

[C++](../scripts/decimal_insertions.cpp) enumerates all 256 bit strings directly. [Python](../scripts/decimal_insertions.py) constructs the endpoint necklaces and rotates their graphs. The comparison covers every count in the table, all width maxima, and the numbers of survivors after each round. Add `--lean` to replay the two positive examples.

```sh
xmake -b decimal_insertions
python3 scripts/decimal_insertions.py --search
```
