# Nine width changes determine the outer digit sum

**English** · [简体中文](decimal-gauge.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** A decimal example starts at 549. The next eight additions give the width changes `10100100`. The start could also have been 609. The ninth bit is 0 for 549 and 1 for 609. This single extra bit distinguishes sums 14 and 15. **Nine bits always determine the sum, at every input width.**

## 1. What each observation tells us

Keep adding the decimal reversal, even at palindromes. Write $T$ for one addition, $H,L$ for the first and last digits and $A=H+L$. A one-digit input contributes its digit twice. Write $G$ for the increase in width from the current integer to its successor. Thus $G$ is either 0 or 1. The first observation is at time zero.

| Observed | Determined | Least length | A pair agreeing for one less |
|---|---|---:|---|
| $G$ | $A(x),L(Tx)$ | 9 | 549, 609 |
| $G$ | $H(Tx)$ | 10 | 126, 156 |
| $H$ | $G(x)$ | 7 | 10, 10989 |
| $H$ | $L(x),A(x)$ | 10 | 100311, 1901590 |
| $L$ | $H(x),A(x)$ | 2 | 10, 20 |
| $L$ | $G(x)$ | 3 | 18, 158 |
| $A$ | $G(x)$ | 2 | 18, 158 |

The shift by one step in the first two rows matters. The starts 12 and 21 both give 33. They have the same growth record forever and different initial digits at both ends.

Among the 512 binary words of length nine, **exactly 142 occur**. The [table](../results/decimal_gauge.json) gives each word, its sum, its least start and counts by input width through seven digits. Every word already occurs by that width. Exactly four eight-bit prefixes admit different sums.

| Prefix | Sum if 0 follows | Sum if 1 follows |
|---|---:|---:|
| `00010101` | 2 | 1 |
| `00100100` | 2 | 3 |
| `10001010` | 10 | 11 |
| `10100100` | 14 | 15 |

## 2. A two-pair calculation

Let $a,b$ be the first two opposite digit sums. Read both streams past the middle and [pad with zeros](decimal-padding.md) beyond the whole word. Put $h$ equal to the carry entering the second pair from the inside on the high side. Each step of the test lets this bit vary freely.

```math
\begin{aligned}
e&=\lfloor(b+h)/10\rfloor,& g&=\lfloor(a+e)/10\rfloor,\\
L'&=a\bmod 10,& H'&=\begin{cases}1&g=1,\\ a+e&g=0,\end{cases}\\
a'&=L'+H',&
b'&=((b+\lfloor a/10\rfloor)\bmod 10)
+\begin{cases}(a+e)\bmod 10&g=1,\\(b+h)\bmod 10&g=0.\end{cases}
\end{aligned}
```

The [column proof](../formal/GaugeColumns.lean) shows that every real step uses one of these choices. Start at all 342 pairs with $1\le a\le18$ and $0\le b\le18$. Put bit $w$ in a mask when the binary record with value $w$ is reachable, earliest bit first. The [four-step checkpoint and five remaining steps](../formal/GaugeGrowth.lean) give disjoint masks for the 18 values of $a$. The [converse](../formal/GaugeWords.lean) checks an actual positive integer for every accepted word. Free carries can overestimate longer languages.

To recover the units from leading digits, run two possible sums in parallel. Equal initial leading digits imply that the sums differ by at most nine. Retain a branch only when both predicted leading digits agree. Two pairs still allow the false match from sums 1 and 2 with nine subsequent leading digits `248171511`. Tracking one more pair rules out the branch from 2. [Lean checks](../formal/GaugeLeading.lean) all pairs of initial sums. The shorter test for growth only has to separate 1 from 9 or 10.

The remaining rules follow from $L(Tx)=A(x)\bmod 10$. Two consecutive units determine the current leading digit by subtraction modulo ten. Two sums give the next leading digit. When $A(x)=9$, the only ambiguous case for growth, the next sum is 18 without growth and 10 with growth.

## 3. What follows for infinite orbits

Say a record repeats with period $p>0$ from time $s$ if its entries at $i$ and $i+p$ agree for every $i\ge s$. Slide the table above along the orbit. [The resulting equivalences](../formal/GaugeOrbit.lean) have precise starting times.

- Growth and the outer sum repeat from exactly the same times. The two end digits also repeat from exactly the same times as each other.
- If growth repeats from $s$, both end digits repeat from $s+1$. They already repeat from $s$ exactly when the units at $s$ and $s+p$ agree.
- All four records have identical sets of eventual periods. This does not assert that such a period exists. Even with one, the inner sums may follow a longer cycle, as in the [alternating example](decimal-phase.md).

The same argument equates their word entropies. Let $N_F(n)$ count the length $n$ records of $F$ over all positive starts. For example,

```math
N_A(n)\le N_G(n+8),\quad
N_G(n)\le N_A(n+1),\quad
N_L(n+1)\le10 N_A(n),\quad
N_A(n)\le N_L(n+1).
```

For the other two directions use $N_H(n)\le N_L(n+1)$ and $N_L(n)\le N_H(n+9)$. Counts are submultiplicative by splitting a word. The limits of $\log N_F(n)/n$ therefore exist, and the constant factors and shifts disappear. This counting consequence is on paper.

## 4. Reproduction

The [C++ search](../scripts/decimal_gauge.cpp) checks all positive inputs below ten million. [Python](../scripts/decimal_gauge.py) groups them by opposite sums with multiplicities and checks the Lean literals. Least starts and counts by width use these computations. The [sharp examples](../formal/DecimalGauge.lean) and the universal statements above are covered by the [two-kernel replay](../results/decimal_gauge_lean.json), apart from the entropy corollary.

```sh
xmake -b decimal_gauge
python3 scripts/decimal_gauge.py
python3 scripts/decimal_gauge.py --lean
```
