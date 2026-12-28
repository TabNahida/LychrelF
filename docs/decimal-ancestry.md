# How many different decimal parents can have parents of their own?

**English** · [简体中文](decimal-ancestry.zh-CN.md) · [Topic index](topics.md)

Write $T(x)$ for decimal reverse-and-add. Fix an output $N$. Among the $n$-digit positive integers $y$ with $T(y)=N$, count those for which $T(x)=y$ for **some positive $n$-digit** $x$. Count each $y$ just once. The output $N$ can have either width.

**Exact maximum.** Let $F_0=0$, $F_1=1$ be the Fibonacci sequence. As $N$ varies, the largest possible count is

```math
M(2r)=\max(1,F_{r-1})\quad(r\ge1),\qquad
M(2r+1)=\left\lceil F_{r+1}/2\right\rceil\quad(r\ge0).
```

For instance the answers at widths 20 and 21 are 34 and 45. The [Lean theorem](../formal/DecimalMaximum.lean) proves both the upper bound and attainment for ordinary integers. The width restriction applies to $x$ and $y$. It matters when the first step adds a digit.

The [unrestricted count](decimal-parents.md) allows both earlier widths to vary. For 20-digit and 21-digit targets the respective maxima become 290 and 556.

## Two targets on the orbit of 196

Put $w=T^t(196)$ and $N=T(w)$. The table shows **how many decimal digits** each exact count has. In these two cases every possible width is accounted for. A root is an integer with no positive predecessor.

| $t$ | Digits of $w$ | All $y$ | $y$ with a parent | Roots $y$ | All $x$ two steps away |
|---:|---:|---:|---:|---:|---:|
| 1,000,000 | 414,302 | 137,457 | 2,512 | 137,457 | 142,374 |
| 10,000,000 | 4,139,969 | 1,369,023 | 24,077 | 1,369,023 | 1,417,850 |

The last row has over $2\times10^{1369022}$ roots. The fraction of immediate parents that have a parent is below $1/10^{1344945}$. The two large counts agree in the leading digits but the [exact fingerprints](../results/decimal_ancestry.json) distinguish the total from the root count.

In both rows **each** $x$ and $y$ in the table is a Lychrel number if and only if 196 is. This holds both with and without the initial palindrome test. Here is the check.

1. The first two opposite digit sums of $w$ are $(18,11)$ or $(17,14)$. Thus $N$ gains a digit and begins with 1, ending in 8 or 7. If $y$ had the width of $N$, the addition would have given a leading digit at least as large as the last digit. So every $y$ has the width of $w$.

2. At fixed width the output determines the sums and the central digit. Thus every $y$ has an odd sum and cannot be a palindrome. Its first pair sums to at least 17, so its leading digit exceeds 1. A shorter $x$ could only produce a leading 1.

3. The first two sums of $x$ are forced to be $(9,5)$ or $(8,17)$ by the column equations below. This rules out a palindrome at $x$ too. All the paths then share the same future from $N$. The [finite check from 196](decimal-orbit.md) excludes earlier palindromes. The infinite question is still open.

## Why the Fibonacci numbers appear

At fixed width, equal outputs imply the same opposite sums. To see this, remove an outside pair of sum $s$, leaving $k$ inner digits with mirror sum $R$. The full output is $s+10(s10^k+R)$. Distinct possible $s$ would differ by at least 10 by reduction modulo 10, which is impossible since $0\le R<2\times10^k$. Repeat inwards. See the [uniqueness proof](../formal/ImagePairs.lean).

For $T(x)=y$ let $a,b$ be the current high and low digits of $y$, with prescribed $s=a+b$. Write $u$ for the corresponding sum in $x$. The outer carries $(H,C)$ and next inner carries $(h,c)$ satisfy

```math
u+h=10H+a,\qquad u+C=10c+b,\qquad 0\le u\le18.
```

Each path determines one $y$. Different paths cannot give the same $y$, by uniqueness applied at $x$. To count every $x$ instead, weight each edge by $\min(u+1-f,19-u)$ where $f=1$ at the first pair and 0 elsewhere. The center, when present, has a unique solution if its parity allows one.

In order $00,11,10,01$ let the four path counts be $(A,B,C,D)$, starting at $(1,0,0,0)$. For an upper bound it suffices to use the following two updates. The letter $C$ now denotes a count.

```math
\begin{aligned}
s\text{ even} &\quad (A,B,D,C),\\
s\text{ odd}  &\quad (D,C,A+C,B+D).
\end{aligned}
```

Indeed $a-b=h-C+10(c-H)$ in the carry notation. An even sum forces equal digits. An odd sum allows a difference of one and, at sum 9 only, the extra extreme pairs $(0,9)$ and $(9,0)$. Allowing both types at every odd sum gives the displayed upper bound.

After $m$ odd sums the total is $F_{m+1}$ and $C+D=F_m$. At even width take $A+B$. At odd width the parity of the central digit selects either $A+C$ or $B+D$. For $u=A-B$ and $v=C-D$, an odd step preserves $\max(|u|,|v|,|u+v|)$ and an even step increases it by at most a factor of two.

With no even sum, the two central counts differ by at most one. With one even sum they differ by at most two and the total is only $F_r$. With two or more, the whole total is at most $F_{r-1}$. This proves the bound. To attain it take outer sum 17 and all remaining sums 9, choosing the better central parity. At widths 1 and 2 take the intermediate integers 2 and 99.

## Verification

The [C++ computation](../scripts/decimal_ancestry.cpp) uses GMP integers. A [separate Python calculation](../scripts/decimal_ancestry.py) solves the equations backwards, checks the complete counts and exhausts all inputs through four digits. The [kernel report](../results/decimal_ancestry_lean.json) concerns the general theorem. The large counts use finite arithmetic.

```sh
xmake -b decimal_ancestry
python3 -m unittest tests.test_decimal_ancestry
python3 scripts/decimal_ancestry.py --formal
```

Use the directory saved by the [orbit commands](decimal-orbit.md) for the long check.

```sh
python3 scripts/decimal_ancestry.py --long build/orbit-check
```
