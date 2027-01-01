# Exponentially many inputs meet two copies of 196 after nine additions

**English** · [简体中文](decimal-nine.zh-CN.md) · [Topic index](topics.md)

**An unconditional result for arbitrarily long orbits.** At every decimal width $L\ge41$, at least $10^{\lfloor121L/200\rfloor-8}$ different starting integers have exactly the same palindrome times as a specified pair of copies of 196. From addition nine onward, the **integers themselves** agree forever, including after the copies start to interact. This leaves open whether either orbit ever hits a palindrome.

Write $T$ for adding the decimal reversal and $W_t$ for the number of digits in $T^t(196)$. The reversal uses the full ordinary representation, with no leading zeros. For example, the following 45-digit input and $196(10^{41}+1)$ agree at step nine.

```text
514999889229391092999240210050010400800158000
→ 1075547000000000000000000000000000000000010755470   (9)
```

## 1. The precise bound

Take any even $L\ge42$, or an odd $L$ with $L=29$ or $L\ge33$. Set $p=L\bmod2$, $d=L-3-p$ and $\alpha=123-2p$. The number of positive $L$-digit integers $x$ with both properties below is at least

```math
10^{\lfloor\alpha L/200\rfloor-8}.
```

* None of $x,T(x),\ldots,T^8(x)$ is a palindrome.
* $T^9(x)=10755470(10^d+1)$.

Since $T^9(196)=10755470$ and $d\ge8$, the second expression is exactly the ninth term of the orbit from $196(10^d+1)$. [Separated copies](../formal/SeparatedCopies.lean) reproduce the additions of a single copy as long as its width stays at most $d$. The first nine terms of 196 also pass the strict test. Determinism now gives three consequences.

1. At **every time**, $x$ and the double copy have the same palindrome test. After step nine equality of the actual integers guarantees this without a width restriction.
2. Through step $t$ the test also agrees with **196 itself** whenever $W_t\le d$. Uniformly in parity, $L\ge\max(41,W_t+4)$ suffices. This improves the sufficient width and exponent of the [three-step construction](decimal-pell-lift.md).
3. If the [padding guarantee](decimal-padded.md) holds for $k$ zeros through step $t$, the inputs here avoid palindromes through $t$ whenever $L\ge2k+6$. Indeed the double copy has $d-3=2\lfloor(L-6)/2\rfloor$ zeros in its gap. The extra zeros can be part of the middle.

The first two statements compare schedules, so neither assumes a delay for 196. The third requires a separate guarantee. The [arbitrary-middle version](decimal-nine-open.md) gives a larger count when there is room in the middle.

## 2. Reading pairs from the outside

Fix the sums of the first eight opposite digit pairs, starting with the first and last digits. The [entry calculation](../formal/NineEntry.lean) verifies all nine boundary updates. The odd first sum excludes a palindrome at time zero. At times one through eight the fixed outer blocks contain a mismatch. A bit of 1 records a gain in width.

| Parity of $L$ | Eight sums | Ordered splits | Width gains | Zeros between the two final blocks |
|---|---|---:|---|---:|
| Even | `9 12 6 9 1 9 8 9` | 7,938,000 | `110000111` | $L-11$ |
| Odd | `5 1 4 17 14 10 8 8` | 364,500 | `010000111` | $L-12$ |

For each of the nine additions keep two carry bits $a,b$ and optionally a delayed digit. If $w$ is the unread middle, let $M(w)$ be its value plus the value of its **fixed-width** reversal. A valid step writes

```math
M(w)+a=b\,10^{|w|}+[v],\qquad |v|=|w|.
```

Here $[v]$ denotes the value of the remainder word. If a digit was delayed by a width gain, prepend it to $v$ for the next step. Otherwise use $v$ unchanged. Nine such triples make a state, stored in nine six-bit fields.

When reading another pair of sum $q$, try both high carries $k$ from the smaller middle. The two new digits and carry conditions are

```math
\ell=(q+a)\bmod10,\quad u=(q+k)\bmod10,\quad
a'=\lfloor(q+a)/10\rfloor,\quad b=\lfloor(q+k)/10\rfloor,\quad b'=k.
```

Without delay the sum for the next addition is $\ell+u$. With delayed digit $h$ use $\ell+h$ and save $u$ for the smaller middle. After nine rows the sum must be zero, forcing both digits to zero. [The local proof](../formal/NineStep.lean) extends any successful smaller middle using every ordered split of $q$.

## 3. Counting inputs without counting a carry choice twice

A vertex is a **set of states**. Each sum $q$ labels at most one outgoing edge. Every state in its destination must have a valid predecessor at the source. Different carry histories for the same input therefore contribute only once. An interior pair has $\min(q+1,19-q)$ ordered splits. The outermost pair excludes splits beginning with zero. At an accepting vertex choose just one working centre, empty for even lengths or a single digit for odd lengths.

| Parity | Vertices | Edges | Accepting vertices | Entry depth $s$ | Root coefficient $v_0$ |
|---|---:|---:|---:|---:|---:|
| Even | 2,312 | 7,254 | 8 | 21 | 1,831,108,351,686,458,958,070 |
| Odd | 963 | 2,901 | 28 | 14 | 72,557,879,279,209 |

Let $A$ be the weighted adjacency matrix. Start $f_0$ with one at each accepting vertex and zero elsewhere, and set $f_{j+1}=Af_j$. The [counting lemma](../formal/NineCount.lean) gives a lower bound for centres with $j$ pairs. [C++](../scripts/decimal_nine.cpp) uses $A^{400}$ applied to the all-ones vector, scales the result down until it is bounded by $f_s$, then rounds down. Only the following **integer inequalities** for the resulting vector $v$ are needed.

```math
0<v\le f_s,\qquad
Av\ge17v\quad(p=0),\qquad
100Av\ge1623v\quad(p=1).
```

The inequalities are componentwise. Positivity of the weights gives the corresponding bound at every larger depth by [induction](../formal/NineRate.lean). Multiplication by the outer split count gives the entry estimate at width 58 or 45. The [power comparison](../formal/NinePower.lean) checks $17^{200}\ge10^{246}$ and $1623^{200}\ge100^{200}10^{242}$ as well as both entry constants. The remaining smaller widths in section 1 use the saved levels directly. The graph need only certify a subset of the inputs, so the exponents need not be optimal.

## 4. Reproduction

[Graphs and examples](../results/decimal_nine.json) · [Orbit proof](../formal/NineOrbit.lean) · [Kernel replay](../results/decimal_nine_lean.json)

```sh
xmake -b decimal_nine
python3 -I -B scripts/decimal_nine.py --verify
python3 -I -B scripts/decimal_nine.py --lean
python3 -B -m unittest tests.test_decimal_nine
```

[Python](../scripts/decimal_nine.py) checks each proposed edge backwards, evaluates centres by integer arithmetic and regenerates the Lean modules. Lean and Nanoda each replayed 20,243 declarations and rejected a damaged proof of `NineDecimal.all_widths`.
