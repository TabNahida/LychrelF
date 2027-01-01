# Replacing zeros while preserving the orbit after three additions

**English** · [简体中文](decimal-pell-lift.zh-CN.md) · [Topic index](topics.md)

**A finite exclusion with many more starting integers.** For every $r\ge0$, at least the following number of decimal integers with $33333340+r$ digits avoid palindromes at times **0 through 100,733,743**, inclusive.

```math
3\cdot10^{18027210+r}.
```

The [original construction](decimal-guard.md) gave $56\cdot10^r$ at the same lengths. Here the two zero blocks can be replaced by many nonzero digit strings. The replacements merge with the old inputs at time three. The count uses the [four carry states](decimal-pell.md) and the exclusion time comes from the [separate verification of the zero-padded family](decimal-reach.md). Neither step assumes that 196 avoids palindromes forever.

## 1. A closed path of carries

Begin with $X_0=196\,0^g\,V\,0^g\,196$, where the notation indicates digit strings. Let $r$ be the length of $V$. For now take $g\ge4$ and $r>0$. Keep $V$ and the three outer sums $7,18,7$. In place of the zeros, read $g$ opposite digit pairs along a path from 00 **back to 00** in the [transition table](decimal-pell.md). Here 00 means that both specified carries are zero.

For example, with $g=4$ the successive pair sums can be $4,14,14,4$. There are $5^4=625$ ordered choices for these pairs. The first addition does not carry across the boundary of $V$. The two resulting gap words have opposite digits summing to nine.

Write $A_g$ for the weighted number of paths from 00 to 00 of length $g$. For $g\ge1$,

```math
A_g=\frac{5^g}{2}(P_{g-1}-g+1).
```

Indeed the sum of the 00 and 11 terminal counts is $5^gP_{g-1}$. After dividing by $5^g$, their difference is $1-g$. Both identities follow by [induction on the four carry states](../formal/PellBandCount.lean). The 11 terminal state cannot be included in this count because it changes the carry boundary at the centre.

## 2. Two changes cancel on the third addition

Require the two end digits of $V$ to sum to 5, 6, 7 or 8. If $r=1$, count its single digit twice. For a fixed-width word $W$, let $M(W)$ be the sum of its value and the value of its full reversal. Set $F=10^r$, $D=10^{g+3}$ and $S=10^{2g+r+3}$. Write $Y$ for $M(V)$ in exactly $r$ digits. Then

```math
M(Y)=F+Z,\qquad 0\le Z<F,\qquad Z\bmod10\le7.
```

To see this, let the end sum of $V$ be $q$. The last digit of $Y$ is $q$, its first digit is $q$ or $q+1$, and their sum lies between 10 and 17. This is a [sufficient test](../formal/PellSlot.lean). It leaves 2 choices at width one and $30\cdot10^{r-2}$ at widths $r\ge2$, including leading zeros.

Let $X$ be a replacement from section 1. In the first image both outer blocks are `887`. The second images are

```math
\begin{aligned}
T^2(X_0)&=1675S+(F+Z)D+1675,\\
T^2(X)&=1676S+(Z+1)D+675.
\end{aligned}
```

In the outer blocks, `1675 … 1675` becomes `1676 … 0675`. One digit rises by one and the opposite one falls by one. The same cancellation occurs inside. The leading 1 of the middle disappears and its last digit rises by one, without a further carry. All mirrored sums therefore agree. Neither initial input nor either of its first two images is palindromic. The [merger theorem](../formal/PellTransfer.lean) gives

```math
T^i(X)=T^i(X_0)\qquad(i\ge3).
```

For instance, the two following inputs give the same number at step three. The two nonzero gaps in the second line are read from opposite ends.

```text
19600001960000196
19605501964994196

T^3 = 743600074360007436
```

## 3. Transferring an exclusion at every length

Suppose every $X_0$ with a given $g\ge4$ and any finite middle avoids palindromes through step $t$. At each fixed $r>0$ multiply the number of allowed middles by $56A_g$. These are distinct ordinary inputs. For $r=0$, $X_0$ reaches $7436(10^{2g+3}+1)$ on step three, so the [shorter-width part of the exact count](decimal-pell.md) applies. In all cases the following is a lower bound at width $2g+6+r$.

```math
3\cdot10^{r+\lfloor 53(g-1)/49\rfloor}.
```

Here are the integer estimates behind the exponent. For $k\ge1$, $(3\cdot5^k P_k)^{49}\ge10^{53k}$. Check the first four values, then use $29P_{k+1}\ge70P_k$ for $k\ge4$ and $350^{49}\ge29^{49}10^{53}$. Also $3P_{g-1}\ge5(g-1)$ gives $A_g\ge5^{g-1}P_{g-1}$. [Lean verifies the power inequality](../formal/PellBound.lean) and [the transfer](../formal/PellInherited.lean) for every $r$.

The theorem takes the zero-padding guarantee as a hypothesis. Substituting $g=16666667$ from the [long finite certificate](decimal-reach.md) gives the opening result. The same transfer works with [smaller padding bounds](decimal-padded.md).

## 4. Matching the actual palindrome schedule of 196

A different conclusion holds even without an exclusion hypothesis. Fix any time $t$ and let $w$ be the width of $T^t(196)$. At every length $L\ge\max(17,2w+3)$ there are at least

```math
10^{\lfloor 53L/98\rfloor-4}
```

positive inputs whose palindrome test agrees with that of 196 at **every** step from zero through $t$. The [all-width theorem](../formal/PellLengths.lean) uses two constructions.

* For $L=2k+8$ the [two-copy count](decimal-pell.md) gives at least $28\cdot10^{\lfloor53(k+1)/49\rfloor}$ starts. The weaker width requirement $w\le L-3$ already suffices here.
* For $L=2g+9$ take $V$ of width three with centre 9 and end sum 7. All eight such middles, including `097`, give the same first image as `196`. There are $448A_g$ starts. They reach $7436(D^2+D+1)$ on the third step. [The three-copy proof](../formal/PellTriple.lean) applies until the individual copies exceed $g+3$ digits.

For example the odd construction gives 280,000 inputs at width 17 and 5,600,000 at width 19. These are counts of a specified family. There may be other inputs with the same schedule. The sufficient width grows with the horizon, so the result leaves the infinite orbit of any fixed decimal candidate open.

## 5. Reproduction

The [independent integer checks](../tests/test_decimal_pell.py) include all 625 ordered gap fillings at $g=4$ for one choice of outer blocks and middle. The [machine-readable examples](../results/decimal_pell.json) and [kernel replay](../results/decimal_pell_lean.json) use the same script as the two-copy count.

```sh
python3 -I -B scripts/decimal_pell.py --pack 4 196
python3 -I -B scripts/decimal_pell.py --bound 16666667 0
python3 -B -m unittest tests.test_decimal_pell
```
