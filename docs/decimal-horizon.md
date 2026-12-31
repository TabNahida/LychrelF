# When do outer sums recover every possible palindrome time?

**English** · [简体中文](decimal-horizon.zh-CN.md) · [Topic index](topics.md)

Take the decimal integer $x>0$ of width $w$. Read its digits in both directions, all the way through the number, then pad with zeros. The first $d$ sums of the two streams form the word $Q_d(x)$. A **completion** is a positive integer of width at least $2d$ with these same outer sums. For 196 and $d\ge3$ the prescribed word is $7,18,7$ followed by $d-3$ zeros.

**For 196, the following two statements are equivalent.**

* 196 never reaches a palindrome.
* For every $d\ge6$, **every** completion of $Q_d(196)$ avoids a palindrome in the first $1+\lfloor5(d-6)/3\rfloor$ additions.

[Lean proves this equivalence](../formal/RefineHorizon.lean). The universal condition on the second line is open. At a fixed depth the condition concerns infinitely many starting integers, but it covers only finitely many additions.

## 1. An exact finite test

Fix a horizon $n\ge1$ and continue through palindromes. Use the [two choices of high carry](decimal-refine.md) freely at every step at a constant depth $d$. Record a mark when the two visible output streams coincide. A sufficient depth for any starting integer is

```math
d\ge w+3+\left\lfloor\frac{3(n-1)+6}{5}\right\rfloor.
```

For 196 it suffices to take $d\ge 6+\lfloor(3(n-1)+4)/5\rfloor$. At 1,000 steps this gives **606 pairs**, compared with 1,002 from the [one-pair-per-step bound](../formal/RefineExact.lean). These are sufficient depths. Individual examples can require much less.

At any such depth the following sets of times in $1,\ldots,n$ are **identical**.

1. Times when the ordinary orbit of $x$ reaches a palindrome.
2. Times when some path in the free-carry graph has a mark.
3. Times when some completion reaches a palindrome, even if its width is fixed in advance to any $L\ge2d$.

At each permitted width, **one completion realizes the entire set at once**. Use two copies of $x$ in the same order, separated by $L-2w$ zeros. The gap has room for at least $n$ gains. [The two copies](../formal/EchoZeros.lean) evolve separately through the horizon, so the whole integer is symmetric exactly when the reference is. Other completions can miss visits. None can add an earlier or different time within the horizon.

For example, 19 reaches palindromes at steps 2, 3 and 4 in the first twelve additions. The depth-two graph also marks 5, 7, 8, 9, 10, 11 and 12. The sufficient depth 12 recovers just the true three times. For 196, depth three marks 6, 10 and 12, even though [no completion can hit before step 10](decimal-delay.md) and 196 itself has no hit in that interval.

## 2. Why changing the carry cannot create a false time

Every true addition supplies a legal high carry. The difficult direction is to start with an arbitrary path, whose successive bits may be inconsistent with any single integer.

**One step.** Suppose the word agrees with all $w$ opposite sums of the current reference, followed by $k$ blank pairs. [Make a temporary integer](../formal/RefineReal.lean) by using the actual end digits of the reference for those $w$ positions. Realize the rest of the $d$ sums by any valid splits. Add one final pair of zeros or nines, forcing the desired high carry regardless of the carry from farther inside. The ordinary addition now gives exactly the chosen successor word. We can construct a new integer for the next step.

**Several steps.** Reserve three more sums beyond the blank pairs. This allows the [copy bound](copy-budget.md) to follow the path. It charges one blank pair if either the reference gains a digit or a high carry reaches the blanks. Write $u$ for the total charged and $P_j$ for the price at step $j$, determined by the reference and those three sums. The price does not depend on the rest of the temporary integer. The cut at the end of the blanks stays fixed or moves outwards. Thus there is always room for the three sums.

```math
5u+P_j\le 3j+P_0,\qquad 0\le P_j,\qquad P_0\le6.
```

The initial triple is zero, giving $P_0=4$ for 196. [Induction on the path](../formal/RefineBudget.lean) proves the estimate even when the temporary integer changes. At the input of the last tested addition only $n-1$ charges have been considered. We still have the complete reference sums. By the [half-width criterion](../formal/RefineMatch.lean), agreement with just the first $\lceil w/2\rceil$ sums of the current reference is already enough for a mark to imply a genuine palindrome at the next step.

## 3. The earliest possible time

Let $h_d(x)$ be the earliest positive palindrome time over all completions of $Q_d(x)$, with value infinity if no completion ever hits. As $d$ increases, the family shrinks, so $h_d(x)$ is nondecreasing. [The formal results](../formal/RefineHorizon.lean) express inequalities using the predicate `Delay` to avoid choosing a value for infinity.

* If $x$ first hits at step $t$, then $h_d(x)=t$ for every depth satisfying the bound in Section 1 with $n=t$. The minimum is attained at **every** width from $2d$ on.
* If $x$ never hits at positive times, then for $d\ge w+3$ we have

```math
h_d(x)>\left\lfloor\frac{5(d-w-3)+7-P_0}{3}\right\rfloor.
```

In particular, unbounded delay is necessary and sufficient for the original positive-time Lychrel condition on **one fixed integer**. If a true hit occurs, two sufficiently separated copies reproduce it at any prescribed depth, so delays cannot grow without bound. For 196 the starting value is asymmetric too, and the two conventions agree. Finite lower bounds at finitely many depths, however large, do not establish unbounded growth.

[The two proof checkers](../results/decimal_refine_lean.json) replayed 3,796 declarations, including the [exact sets of times](../formal/RefineWitness.lean). Both rejected a deliberately damaged proof. The [104-sum numerical calculation](decimal-refine.md) uses the soundness theorem at a different cut and is checked separately.

```sh
python3 -m unittest tests.test_decimal_refine
python3 -I -B scripts/decimal_refine.py --lean
```
