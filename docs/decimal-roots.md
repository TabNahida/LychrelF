# Many roots merge in one step at every large decimal scale

**English** · [简体中文](decimal-roots.zh-CN.md) · [Topic index](topics.md)

Pick any positive decimal integer $n$ and keep applying reverse-and-add $T$, continuing even after palindromes. Its orbit must repeatedly receive large families of new starting points. Each family consists entirely of **nonpalindromic roots**, meaning positive integers that are not palindromes and have no positive predecessor. All members of a family reach the **same** orbit term in one addition.

[Counting active positions across rows](decimal-crowds.md) raised the power of $D$ from $1/2$ to $11/21$. [Sampling the last term at each width](decimal-surge.md) raises it to $3/5$. The explicit square-root bound below is still stronger at smaller widths.

[Uniform time windows](decimal-envelope.md) compare the square-root bound to the new recurrence. For 196, a finite consequence gives 74 disjoint families of at least $2^{496}$ roots each.

## 1. A family at every large scale

Let $w(x)$ be the number of digits of $x$, and $k\ge0$ an integer. Choose an integer $D$ satisfying

```math
S=(k+3)^2+1,\qquad D\ge 2S+2,\qquad w(n)\le D-S.
```

**Theorem.** Some term $x=T^t(n)$ has width $D-S\le w(x)\le D+2$. There are at least $2^k$ different nonpalindromic roots $y$ with

```math
w(y)=w(x),\qquad T(y)=T(x)=T^{t+1}(n).
```

For example, with $D=1000000$ and $k=704$, every seed of at most 500,150 digits has such a family of at least $2^{704}$ roots, all at one common width between 500,150 and 1,000,002. The theorem selects a width in each window. It does not prescribe that width.

**Conditional consequence.** If even one decimal Lychrel number exists under VanLandingham’s convention, there must be infinitely many roots that are Lychrel even under the stricter convention. Indeed, the common image and everything after it occur at positive times on the original orbit. The roots also pass the time-zero test. Taking $k=\lfloor\sqrt{(D-4)/2}\rfloor-3$ for large $D$ gives a lower bound exponential in $\sqrt D$. These roots merge immediately, so this argument does not count disjoint infinite orbits. It leaves the existence question open.

## 2. Four roots that join the orbit of 196

With $D=54$ and $k=2$, the program picks step 57. Its 28-digit term is `1758434620324786522027424867`. Each of the following four roots reaches `9442681822581660752291773438`, the term at step 58.

```text
8443002000001699752289769990
8443602000001699752289709990
8449002000001699752289763990
8449602000001699752289703990
```

In particular each of the four is Lychrel exactly when 196 is. The first 57 steps of 196 are directly checkable. The [finite orbit data](decimal-orbit.md) give a stronger example of the scale theorem. With $D=414299$ and $k=452$, the selected term has 207,273 to 414,301 digits. The millionth term already has 414,302 digits and widths never decrease. Hence each of at least $2^{452}$ roots at that common width avoids palindromes for more than nine million additions.

## 3. Pulling a block back to the rim

Index opposite pairs from zero. A sum $q_i$ is *active* if $1\le q_i\le17$. The other two values, 0 and 18, fix both digits. Colour an input column by 0, 18 or active. Write $l_i,h_i$ for the two output digits produced by the same input sum, before allowing for a new leading digit.

Two local implications drive the proof. They follow from the [ordinary column equations](../formal/DecimalStretches.lean). For adjacent input sums $a,b$ and boundary carries $u,v\in\lbrace 0,1\rbrace$, the two low digits come from $a+10b+u$ and the two high digits from $10a+b+v$, taking only the last two digits of each. This also gives a quick exhaustive check with $19^2\cdot4=1444$ cases.

* If the width stays the same and $l_i+h_i=l_{i+1}+h_{i+1}$ is 0 or 18, the two input columns belong to the same class.
* If the width grows and $l_{i+1}+h_i$ is 0 or 18, the two input columns again belong to the same class. The first output sum cannot be extreme because the new leading digit is one.

Set $r=k+2$ and $m=r+2$, so $S=2+rm$. Start at a term of width $D-S$ and stop at the first subsequent term of width $D$. Such terms exist because the positive integers on an orbit increase strictly and width grows by at most one per step. In the last term inspect $r$ disjoint blocks of $m$ pairs each, starting at indices $2,2+m,\ldots,2+(r-1)m$. The width hypothesis leaves at least one more pair inside.

If every block contains an active pair, select one from each. Otherwise take a block of extremes. The last step grew, so the second rule gives a block of the same length one position closer to the rim on the preceding term, all in one class. If it is active, omit its first two positions to get $r$ usable pairs. If it is constant at 0 or 18, continue backwards using either rule. Every growth moves the start one place toward the rim. Neither type of step reduces the room at the centre. This process must find an active block because the original index is less than $S$ and there were $S$ growth steps. The [formal interval argument](../formal/DecimalIntervals.lean) covers both alternatives.

## 4. Excluding both predecessor widths

Within two further steps we can keep at least $r$ usable pairs and find an interior sum $q_p$ between 2 and 16. Indeed, until such a sum occurs, each chosen pair has sum 1 or 17. Its two output digits are both in $\lbrace 1,2\rbrace$ or both in $\lbrace 7,8\rbrace$ respectively. This preserves activity at its index. A level step immediately produces the desired sum. On growth, if the desired sum still fails to appear, two adjacent positions must have the same sum 1 or 17. The next step then suffices even if it grows. See the [two-step proof](../formal/DecimalSupply.lean).

Write $A_i,B_i$ for the high and low digits in the new root. Choose the preceding low digit $B_{p-1}$ as 0 or 9, whichever permits its split. Put

```math
A_p=\begin{cases}q_p & q_p\le7,\\7 & 8\le q_p\le12,\\q_p-9 & q_p\ge13,\end{cases}
\qquad B_p=q_p-A_p.
```

Both $|A_p-B_p|$ and $|A_p-B_{p-1}|$ lie between 2 and 8. Two digits produced from the same sum can differ only by 0, 1 or 9, as their incoming carries are bits. The first difference excludes an equal-width parent and a palindrome. The second excludes a parent one digit shorter. No other parent width is possible.

After reserving these two positions, at least $k$ of the selected pairs remain. In each choose the smallest or largest possible high digit. Keep all sums, the central digit if present, and a positive leading digit. The $k$ choices can be read back from the high digits. The [split construction](../formal/DecimalSplits.lean) preserves the result of addition, and [the main proof](../formal/DecimalRoots.lean) constructs an injection from $2^k$ indices into ordinary positive integers.

## 5. Reproduce the examples and the proof

The [C++ program](../scripts/decimal_roots.cpp) takes a seed, $D$ and a bit string of length $k$. It prints the time, width, reserved index and free indices, followed by the root. [Python](../scripts/decimal_roots.py) checks the integer addition and solves the possible parent columns directly. The [examples](../results/decimal_roots.json) and the [two-kernel replay](../results/decimal_roots_lean.json) are separate. The latter covers the general theorem, including its conditional statement.

```sh
xmake -b decimal_roots
build/native/decimal_roots 196 54 01
python3 -B -m unittest tests.test_decimal_roots
python3 -I -B scripts/decimal_roots.py --lean
```
