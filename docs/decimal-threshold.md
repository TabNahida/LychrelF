# Exactly when almost all starts must have no predecessor

**English** · [简体中文](decimal-threshold.zh-CN.md) · [Topic index](topics.md)

Take a decimal length $L=2n+2+r$ with fixed parity $r\in\{0,1\}$. Write $T(y)=y+R_{10}(y)$ and use positive integers throughout. A **root** has no positive predecessor under $T$.

Select any collection of next integers $T(y)$. Include every $L$-digit start $y$ with a selected next integer. You may discard any initial palindromes. This includes selecting starts by their later palindrome times, by the exact value at step nine, or by avoidance up to a given time. It excludes selecting only the starts that have a predecessor.

Let $S$ count the selected starts and $E$ those that have a predecessor. Given any function $f$ from natural numbers to natural numbers, are almost all starts roots **uniformly** over all such selections of size $S\ge f(n)$?

**The [exact threshold](../formal/ThresholdLimit.lean).** The answer is yes if and only if, for every fixed integer $k\ge0$,

```math
\frac{f(n)}{2^n n^k}\longrightarrow\infty.
```

Uniformly means that for each positive integer $A$ there is an $N$ such that $AE\le S$ for every $n\ge N$ and every permitted selection with $S\ge f(n)$. No monotonicity of $f$ is assumed. The same threshold holds when all initial palindromes must be discarded.

Thus $2^n n^{100}$ does **not** suffice, whereas the ceiling of $2^n\exp(\sqrt n)$ does. For cutoffs of the form $\lceil c^L\rceil$, the condition is exactly $c>\sqrt2$ for $c>0$. The [three-path bound](decimal-moment.md) gives a much better numerical estimate for the large families associated with 196.

## 1. An explicit uniform estimate

For $n\ge1$ and all integers $k\ge0$, [the following bound](../formal/ThresholdPoly.lean) holds

```math
E\le 4(5/6)^k S + 1800\cdot 2^n(98n)^k.
```

Group starts by the sums of opposite digit pairs and, for odd length, their central digit. This fixes the next integer. The first pair has 90 possible ordered choices and the middle has at most ten. In the other $n$ pairs call a position active if its sum is neither 0 nor 18. There are two ordered choices with inactive sum and 98 with active sum.

If there are at least $k$ active positions, the [Fibonacci bound](decimal-proportion.md) makes the fraction of nonroots at most $2(5/6)^k$ before removing palindromes. In fact $3^b F_{b+2}\le 2\cdot 5^b$ by induction, and a position with three or more splits costs a factor at most $2/3$. At most one palindrome can be removed in each group because $T(y)=2y$ on palindromes. This can at worst double the fraction in any nonempty group.

For any integer $t\ge1$, weight every inactive pair by $t$. The total weight over all starts is at most $900(2t+98)^n$. If fewer than $k$ pairs are active, counting starts without weights costs at most the following [second term](../formal/ThresholdUpper.lean)

```math
900\,t^k(2+98/t)^n.
```

Choose $t=98n$ and use $(1+1/(2n))^n\le2$. This proves the estimate above. First choose $k$ large, then use the cutoff condition at that fixed $k$. If $f$ grows at least as fast as $c^L$ for some $c>\sqrt2$, fixing a sufficiently large $t$ and taking $k$ to be a sufficiently small positive fraction of $n$ even gives exponential decay.

## 2. Why no fixed polynomial suffices

Take length $2m+6+r$. From outside in, prescribe the first opposite sum 18. Among the next $m$ sums choose exactly $j$ equal to 2, and let each other sum be 0 or 18. End with two sums equal to 1. If there is a central digit choose 1. Include all ordered splits. The [two exact counts](../formal/ThresholdLower.lean) are

```math
S=4\cdot 3^j\binom{m}{j} 2^{m-j},
\qquad E=\binom{m}{j} 2^{m-j}\qquad(0\le j\le m).
```

Each sum word specifies a complete class at this width. None of the starts is a palindrome because two sums are odd. All start with 9, ruling out shorter predecessors. In the equal-width inverse computation, the even sums leave the two boundary carries at $(0,0)$. The last two sums give $(1,0)$ then $(1,1)$, with a unique split at each step. The terminal cut accepts an empty centre or the digit 1. Hence exactly one start in each class has a predecessor.

For example, when $m=r=0$ the four starts are `900119`, `901019`, `910109` and `911009`. All reach `1811128`. Only `911009` has a predecessor, for instance `909100`.

If the cutoff condition fails at degree $k$, choose $m=n-2$ and $j=k+1$. The [binomial lower estimate](../formal/ThresholdBinomial.lean) guarantees a family large enough to exceed the cutoff infinitely often. Its nonroot fraction $1/(4\cdot3^j)$ stays positive.

## 3. Verification

[Explicit examples](../results/decimal_threshold.json) · [Kernel replay](../results/decimal_threshold_lean.json)

Both kernels checked 4,401 declarations, including both directions of `DecimalThreshold.threshold`. Both rejected the altered proof. The [independent check](../scripts/decimal_threshold.py) constructs actual two-step trajectories and verifies all 2,186 target classes with $m\le6$ with the [C++ counter](../scripts/decimal_parents.cpp). This theorem counts roots. It does not assert infinite palindrome avoidance.

```sh
xmake -b decimal_parents
python3 -I -B scripts/decimal_threshold.py
python3 -I -B scripts/decimal_threshold.py --lean
```
