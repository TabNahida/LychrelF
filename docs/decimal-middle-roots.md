# How many roots share the next term of 196?

**English** · [简体中文](decimal-middle-roots.zh-CN.md) · [Topic index](topics.md)

Take $u=T^{100000000}(196)$ in decimal, where $T(x)=x+R_{10}(x)$. It has 41,388,546 digits. Among **all** positive integers $y$ with $T(y)=T(u)$, the number without a positive predecessor is about

```math
3.8504464867307327527\times 10^{13361470}.
```

The count itself has **13,361,471 digits**. Every one of these roots is nonpalindromic. They all merge at the next addition and [avoid palindromes through their own step 100,000,000](decimal-checkpoint.md). Each is a decimal Lychrel number if and only if 196 is, under either starting convention. This leaves the infinite question open.

## 1. Keeping a free middle

For $d\ge2$, fix the outer $d$ sums of opposite digits of $u$, starting with 18 and 17. Place an arbitrary fixed string $V$ of $r$ digits between the pairs. A split of a sum $q$ is an ordered pair of decimal digits with that sum. Write $P$ for the product of the split counts. The first pair is forced to be two nines. The second has unequal digits. Every split thus gives a positive nonpalindrome of width $2d+r$. All $P$ choices for the same $V$ have [a common image](../formal/MiddleFlanks.lean). Changing $V$ can change that image.

The upper bounds on the fraction with a parent in this table hold **for each middle separately**, even with leading zeros or an empty middle. The third column is the number of decimal digits of $P$. The last column applies only to $r=0$ and counts roots approximately.

| $d$ | Fraction with a parent | Digits of $P$ | Roots at $r=0$ |
|---:|---:|---:|---:|
| 9,250,000 | $<10^{-5877682}$ | 5,971,859 | $3.8156411\times10^{5971858}$ |
| 18,500,000 | $<10^{-11756459}$ | 11,945,042 | $2.3199574\times10^{11945041}$ |
| 20,694,273 | $<10^{-13150487}$ | 13,361,471 | $3.8504465\times10^{13361470}$ |

The first row guarantees [50,000,000 additions](decimal-chain.md) without a palindrome. Both longer prefixes guarantee [100,000,000 additions](decimal-checkpoint.md). Only the full row with $r=0$ is used to count all parents of $T(u)$. To see why there is no missing width, note that $T(u)$ gains a digit, begins with 1 and ends in 8. An input as long as this output would have outer sum at least 8 by the last digit, so the first digit could not be 1. At the remaining width, [uniqueness of the paired sums](../formal/MiddleFibre.lean) fixes the entire word of sums.

## 2. Exact counts from four states

For $T(x)=y$ with the first digit of $y$ equal to 9, $x$ must have the same width as $y$. Track the two carry bits in the order $00,01,10,11$, high carry first. Begin with the row $(1,0,0,0)$. At each prescribed sum $q$ try all output digits $a,b$ with $a+b=q$ and put an edge from $s$ to $t$ when an input pair sum $p$ satisfies

```math
0\le p\le18,\qquad
p+t_h=10s_h+a,\qquad p+s_c=10t_c+b.
```

At the first pair require $p>0$. Carry out the row products with unit edge weights to obtain $U$, or weight edges by the number of ordered splits of $p$ to obtain $W$. For the first pair the input leading digit must be nonzero. Given the digits and $s$, the next state is unique if it exists. Consequently $U$ counts different outer assignments of $y$. The [mask](decimal-obstruction.md) $M(V)$ of $V$ selects exactly the accepting states. The number of roots is

```math
P-\sum_{s\in M(V)}U_s.
```

The sum of all entries of $U$ is a uniform upper bound on the subtracted term. The table uses integer comparisons with powers of ten. Write $A,B$ for the totals of $U,W$ and $E,F$ for their totals over $00,11$ only. Summing over all $10^r$ middles, let $Y_r$ count starts with a parent and $X_r$ count their parents with all multiplicities. Then

```math
\begin{aligned}
Y_{2k}&=A(19^k-1)/2+E,& Y_{2k+1}&=5A\,19^k,\\
X_{2k}&=B(100^k-10^k)/2+F\,10^k,& X_{2k+1}&=5B\,100^k.
\end{aligned}
```

Hence the number of roots over all middles is $P\,10^r-Y_r$. In the full row the reduced vectors after removing their respective common factors $g_U,g_W$ are

```math
U/g_U=(1,4,2,4),\qquad W/g_W=(127575,9156875,717336,2354625).
```

This gives **exactly** $P-5g_U$ roots, $5g_U$ non-roots and $2482200g_W$ positive integers two steps from $T(u)$ at $r=0$. The [fingerprints](../results/decimal_middle_roots.json) give lengths, leading digits and SHA-256 of the decimal coefficients.

## 3. Why the two formulas differ

For unweighted counts the [four state counts](../formal/CenterPositions.lean) at width $2k$ are $(19^k+1)/2$ for each diagonal state and $(19^k-1)/2$ for each off-diagonal state. At width $2k+1$ all four counts are $5\cdot19^k$. [Summing over routes](../formal/MiddleRoutes.lean) gives the formulas for $Y_r$.

For weighted counts, let $Z$ be the $r$-digit input middle. Complementing each digit pairs mirror sums below $10^r-1$ with those above. Equality requires every opposite sum to be 9, since the low column then determines the next carry to be zero. This gives $10^k$ inputs for $r=2k$ and none for $r=2k+1$. The equality cases are accepted in both diagonal states only. This proves the formulas for $X_r$. For one fixed middle the mask alone does not count these multiplicities.

## 4. Reproduction and scope

[C++ with GMP](../scripts/decimal_middle_roots.cpp) enumerates input sums and removes common factors every eight pairs. [Python](../scripts/decimal_middle_roots.py) instead solves for the sums from the two output digits and divides at different positions. The large check compares full integers before recording their fingerprints. The short check enumerates 381 prefixes through six digits. Use the [100-million-step endpoint](decimal-guard.md) as a decimal text file for the long check.

```sh
xmake -b decimal_middle_roots
python3 -I -B scripts/decimal_middle_roots.py
python3 -I -B scripts/decimal_middle_roots.py --long build/point100.dec
python3 -I -B scripts/decimal_middle_roots.py --lean
python3 -B -m unittest tests.test_decimal_middle_roots
```

[Lean](../formal/MiddleRoots.lean) proves the fixed-middle and aggregate root counts, distinctness, nonpalindromicity for the stated prefix, and the full even-width classification. [Two kernels](../results/decimal_middle_roots_lean.json) checked 3,896 declarations and rejected a changed proof. The weighted calculation, specific large counts and finite trajectory checks are separate. Compare the [maximum by width](decimal-parents.md) and the [two earlier checkpoints](decimal-ancestry.md).
