# The exact zero buffer for 196 through 139 additions

**English** · [简体中文](decimal-padded.zh-CN.md) · [Topic index](topics.md)

Put any finite digit string $V$ between two copies of `196`, with $k$ zeros on each side of the middle. The middle can be empty and its leading zeros count. **Twenty-four zeros on each side are necessary and sufficient** to exclude a palindrome in the first 139 additions for every middle. With 23 zeros per side the middle `1051390070039919999949` gives a first palindrome on addition **105**.

```math
X(k,V)=196\;0^k\;V\;0^k\;196.
```

Juxtaposition means concatenation. **The original integer 196 is a separate case.** It inherits all the lower bounds below. The examples of palindromes reached by longer integers give no upper bound on its first visit. The [all-time criterion](decimal-horizon.md) would require unbounded delays.

## 1. Where the minimum changes

For each cutoff $n$, take the smallest $k$ such that every middle avoids palindromes at times $1,\ldots,n$. In each row after the first, decrease this $k$ by one and use the middle shown. Its first hit is the **first** step of that row's interval. The empty string is denoted by $\epsilon$.

| Cutoff $n$ | Minimum $k$ | Middle for $k-1$ |
|---:|---:|:---|
| 1–9 | 0 | — |
| 10–13 | 1 | $\epsilon$ |
| 14–15 | 3 | `004` |
| 16–24 | 5 | `00005966` |
| 25–30 | 7 | `009` |
| 31–63 | 9 | `1901199` |
| 64–69 | 13 | `10001794419` |
| 70–84 | 17 | `30100000200359939` |
| 85–104 | 20 | `7102800001140799999` |
| 105–139 | **24** | `1051390070039919999949` |

For example, $k=17$ works through step 84. At step 85 each of $k=17,18,19$ can fail. The respective middles `045019998996`, `0880002494999` and `7102800001140799999` attain the same first-hit time. The [starts and final palindromes](../results/decimal_padded_lower.json) allow direct integer replay.

Both directions of the threshold follow from nesting. A guarantee at $k$ applies at any larger padding. Conversely, at a smaller padding one can absorb the removed zeros into the middle and use **the same integer**. The [Lean threshold theorem](../formal/PaddedLevels.lean) proves the two implications.

## 2. Why the lower bounds transfer to 196

Read a positive integer from both ends, continuing through the whole word and then using zeros. Add the two streams column by column, without carries. The prescribed sums at depth $d=3+k$ are

```math
Q_d=(7,18,7,\underbrace{0,\ldots,0}_{k}).
```

The literal words $X(k,V)$ have precisely these sums. For every middle of length $r$, allowing all splits of the first three sums gives $7\cdot1\cdot8=56$ starts with the same first addition. There are therefore $56\cdot10^r$ such starts of width $2d+r$. The outer sum 7 is odd, excluding a palindrome at step zero as well.

The proof of exclusion works even if the two readings overlap. For 196 the first three sums are $1+6,9+9,6+1$, followed by zeros forever. Thus 196 itself satisfies every recorded prefix. [Lean checks both the literal construction](../formal/Padded196.lean) and [this transfer](../formal/PaddedLevels.lean).

## 3. When an apparent match has no integer behind it

First let the high carry entering the known block be chosen afresh at every step. A mark means that the visible ends match. This gives a lower bound on the true first hit. The table shows the **earliest** such mark for each padding in the range.

| Zeros $k$ per side | First free mark |
|---:|---:|
| 9 | 31 |
| 10–12 | 64 |
| 13–17 | 70 |
| 18–20 | 85 |
| 21–24 | 105 |
| 25–27 | 152 |
| 28–31 | 166 |
| 32 or more | After 200, if any |

At the left end of an interval an exclusion tree branches on **both** high carries, with no further assumptions. At the right end an explicit path attains the time. Cropping a transition gives a legal transition at a shorter cut, using the actual intervening carry. It also preserves a mark. This proves the interval by projection. The last row needs only the lower bound.

Even the [two rules linking adjacent carries](decimal-delay.md) allow the following 70 bits at $k=17$. They first mark the ends at step 70.

```text
0000000000100111010000001010110100000100000000000000010111000001000000
```

In a real integer, the next pair of input digits has **one** sum between 0 and 18. Split into all 19 cases before evolving the word. Further splits can use the same rule. For $k=17$ just 15 split nodes, together with six applications of the rule forcing a zero carry, suffice to exclude every hit through step 84. The full certificate has 15,749 nodes. At $k=9$ a single split moves the lower bound from 31 to 64.

## 4. Shortest witnesses and longer delays

At $k=9$ exactly **135** strings of seven digits attain step 64, and no shorter string does. In the [profile notation](decimal-delay.md) the two possibilities are `89I7` and `8EI2`. Their ordered splits give $9\cdot10\cdot1+9\cdot5\cdot1=135$. The smallest such middle is `0097998`. At $k=11,12$ the shortest lengths of the complete starts are both 41, with middles of lengths 13 and 11 respectively.

[The shortest-length table](../results/decimal_padded.json) covers $0\le k\le15$ and checks 638,378,696 profiles. At larger paddings we make no shortest-length claim. Beyond the sharp thresholds above, the following guarantees hold for every finite middle.

| Zeros per side | Additions excluded |
|---:|---:|
| 25 | 151 |
| 28 | 165 |
| 32 | 200 |

## 5. A 74-digit witness and its independent replay

Here are four middles with first palindrome at time 105. At $k=24$ the free-carry prediction still says 105, but the [28,021-node proof](../results/decimal_padded_lower.json) excludes **every** hit through 139. It uses five splits and one forced carry.

| $k$ | $V$ | Width of first palindrome |
|---:|---|---:|
| 20 | `4305000052909979999` | 111 |
| 21 | `0605202004009999096` | 113 |
| 22 | `30000900601940299` | 113 |
| 23 | `1051390070039919999949` | 120 |

For the last row the following short check uses no search code. It keeps the middle as text until the integer is complete.

```python
pad = "0"*23
n = int("196"+pad+"1051390070039919999949"+pad+"196")
for t in range(1, 106):
    n += int(str(n)[::-1])
    assert (str(n) == str(n)[::-1]) == (t == 105)
print(n)
```

```text
684886599685970234789830330895785024369599256469768841229956659922148867964652995963420587598033038987432079586995688486
```

The [CUDA search](../scripts/cuda_padded.cu) enumerates sums of opposite digits of $V$ in base 19, outside first and least significant place first. For an odd length the centre digit varies fastest. For $k=23$ the code `A4EACI91G93_` has index 21,570,488,554,102 at length 22. The underscore indicates no centre digit. A CPU filter keeps prefixes whose two-carry proof has not settled the question. At depth six this leaves 421,117 prefixes out of $19^6$. Passing the filter alone proves nothing about a hit.

For $k=24$ and a **24-digit middle**, the depth-six filter for step 140 leaves 84,285 prefixes. Trying all $84285\cdot19^6=3965262080085$ completions of their sum lists gives no hit there. This finite search does not settle step 140 for arbitrary middle lengths.

An optional audit compares widths, palindrome flags and **every sum on every row** against an ordinary digit-by-digit addition. The Lean statements for [the examples](../results/decimal_padded_k20_lean.json) and [the sharp threshold](../results/decimal_padded_k24_lean.json) use the integer witnesses directly. Neither relies on the coverage or ordering of the GPU search.

## 6. Reproduction

The [prefix solver](../scripts/decimal_padded_lower.cpp) starts with full successors, keeps only the prefixes required by their proofs, and checks both carries again at every shorter cut it tries. [Python](../scripts/decimal_padded_lower.py) checks every node by place values. Its checks use the [small](../results/decimal_padded.txt.xz) and [large](../results/decimal_padded_lower.txt.xz) certificates. The [width search](../scripts/decimal_padded.cpp) uses 32 parallel lanes on AVX2 processors and handles diverging widths by ordinary integer columns. The independent check uses Python integers through nine zeros and scalar addition with the opposite split thereafter.

```sh
xmake -b decimal_padded
xmake -b decimal_padded_lower
python3 -I -B scripts/decimal_padded.py --verify --jobs 8
python3 -I -B scripts/decimal_padded_lower.py --verify
python3 -I -B scripts/decimal_padded.py --lean
for k in 17 20 24 25 28 32; do
  python3 -I -B scripts/decimal_padded_lower.py --lean "$k"
done
```

The Lean statements concern arbitrary middle lengths, concrete hits, and the resulting sharp thresholds. The shortest-width counts and the table of free marks are separate finite computations.

With CUDA available, the first invocation below checks the single recorded index. The remaining commands rerun the filtered search at length 22.

```sh
xmake -b cuda_padded
build/native/cuda_padded 23 105 22 22 1 21570488554102
build/native/decimal_padded_lower --frontier 23 105 6 > build/prefixes-23.txt
build/native/cuda_padded --prefixes build/prefixes-23.txt 23 105 22 22 1042727382583
```

To repeat the separate check at length 24, run the following two commands.

```sh
build/native/decimal_padded_lower --frontier 24 140 6 > build/prefixes-24.txt
build/native/cuda_padded --prefixes build/prefixes-24.txt 24 140 24 24 3965262080085
```
