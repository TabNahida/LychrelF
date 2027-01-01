# First palindromes on step 47 at every width from 61 onward

**English** · [简体中文](decimal-separated.zh-CN.md) · [Topic index](topics.md)

**Fix the width before choosing the middle.** Each of the [ten slowest seven-pair words](decimal-seven-pairs.md) still has minimum waiting time 47 at **every** width $L\ge61$. The 107 words of minimum 46 keep that minimum at every $L\ge73$. At any fixed $L\ge664$ all 846,825,858 words have a witness. The same ten have minimum 47, the same 107 have minimum 46, and all others have minimum at most 45. These are sufficient widths.

There are more than $3.2\cdot10^{493}$ different 1,000-digit starts whose first palindrome occurs at step 47. The construction below gives a growth exponent **strictly greater than one half**. It counts a specified family only.

## 1. Copying an entire finite schedule

For base $b\ge2$, let $T_b$ add the ordinary reversal. Write $W(z)$ for the number of digits of $z$ in base $b$. Given $x>0$ and $d\ge W(T_b^t(x))$, start at $y=x(b^d+1)$. Then

```math
T_b^i(y)=T_b^i(x)(b^d+1)\qquad(0\le i\le t).
```

The two copies fit because the widths never decrease. Reversing the padded layout reverses each copy in its own place, so induction proves the formula. The two orbits have identical palindrome tests, even on a last row where the copies just touch. The first $W(x)$ opposite digit sums are unchanged at the start. To prescribe width $L$, choose $d=L-W(x)$.

A witness of width at most 21 hitting by step 45 needs at most $21+21+45=87$ places. Among the other 142,890 witnesses the largest sum of initial and terminal widths is $321+343=664$, attained by 40 words. The [width census](../results/decimal_separated.json) gives bounds 73 and 61 for the two final classes. A lower bound valid over arbitrary lengths still holds when the length is fixed.

## 2. Choosing several different blocks

For each of the ten words there are twelve successful middle profiles at the shortest width 19. One representative per profile gives 120 integers. All have the same sequence of widths and reach 42 digits on step 47. The following are the numbers of distinct values at times 0 through 9, followed by the common value at time 9 and the final palindrome.

```text
120 120 3 3 3 2 2 2 2 1
93029256582717565303028
883796667726627958723327859726627766697388
```

Use a list of blocks and gaps that reads the same in both directions, **without reversing the digits within a block**. Each reflected pair of blocks may use its own representative, and there may be a single centre block. Separate neighbouring low ends by at least 42 places. With zero gaps, all blocks evolve in parallel. A mismatch in an outer block prevents an early palindrome. On step 47 they form a palindrome together.

Before the first addition, reassign each pair of opposite digits without changing its sum. The first image is unchanged. The outer sum 15 excludes an initial palindrome and forces a positive leading digit. For a reflected pair of blocks use all **19** sums of its representative, including twice the centre digit. Multiplying $\min(q+1,19-q)$ over those sums, then adding over representatives, gives $C=3201272698000$ choices. A single centre block gives $K=4807572$ choices.

## 3. Filling the gaps with complementary digits

For each reflected pair of gaps of length $g\ge23$, require all opposite sums in it to be either uniformly zero or uniformly nine. A sum-nine pair of gaps admits $10^g$ ordered fillings. A central gap can use nines only at even length, giving $10^{g/2}$ choices.

Here is why the nines work. Every first image of a block starts with 1, ends with 5 and has 20 digits. Relative to the low end of the block on the right, the gap adds

```math
(10^g-1)10^{19}=10^{g+19}-10^{19}.
```

The left block ends in 6 instead of 5, and the right block starts with a fixed-width zero instead of 1. Neither change propagates. At reflected positions the changes cancel in the sums, including for a central gap. The two layouts agree from **step two** onward. The first image still starts with 1 and ends with 5.

## 4. A recurrence and a strict growth bound

Let $F_L$ count these starts and put $F_L=0$ for $L\le0$. Brackets indicate a condition worth 1 when true and 0 otherwise. The first sum of each block is 15, whereas gap sums are 0 or 9. Reading a whole block of known length and then scanning for the next 15 recovers the layout uniquely. Thus the following cases are disjoint.

```math
\begin{aligned}
F_L={}&K[L=19]+C[L\ge61]\left(1+[2\mid L]10^{(L-38)/2}\right)\\
&+C\sum_{d\ge42}(1+10^{d-19})F_{L-2d}.
\end{aligned}
```

To see a strict gain over $10^{L/2}$, keep just the layouts in which **every gap uses nines**. At $L=62+2n$ divide their count by $C10^{(L-38)/2}$. At $L=103+2n$ divide by $CK10^{(L-57)/2}$. The first choice ends with a central gap. The second ends with a central block. In either case the normalized count $a_n$ satisfies

```math
a_n=1+\lambda\sum_{j=0}^{n-42}a_j,\qquad
\lambda=C/10^{19}.
```

The empty sum is zero. For $n\ge42$ subtraction gives $a_n=a_{n-1}+\lambda a_{n-42}$. Set $z=1+32/10^8$. Since $(z-1)z^{41}<\lambda$, induction gives $a_n\ge z^{n-41}$. In particular

```math
\liminf_{L\to\infty}\frac{\log_{10}F_L}{L}
\ \ge\ \frac{1+\log_{10}z}{2}\ >\ \frac12.
```

## 5. Scope and reproduction

[Lean](../formal/SeparatedCopies.lean) proves the two-copy identity in every base, the version with an inner orbit of constant width difference, and the preservation of the first image under redivision. [Two kernels](../results/decimal_separated_lean.json) checked 3,070 declarations each. The census and the 120 synchronized schedules are separate integer computations. The gap cancellation and recurrence above are elementary arguments. [Tests](../tests/test_decimal_separated.py) check sample layouts and the counts.

```sh
python3 -I -B scripts/decimal_separated.py --lookup F5926II 61
python3 -I -B scripts/decimal_separated.py --count 1000
python3 -I -B scripts/decimal_separated.py
python3 -I -B scripts/decimal_separated.py --lean
python3 -B -m unittest tests.test_decimal_separated
```
