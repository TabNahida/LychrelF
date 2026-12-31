# A twelve-nineteenths exponent for roots entering any decimal orbit

**English** · [简体中文](decimal-radii.zh-CN.md) · [Topic index](topics.md)

Starting from **any** sufficiently large $D$-digit positive integer, within $5D$ decimal reverse-and-add steps, a single term receives at least $2^{cD^{12/19}}$ different nonpalindromic roots in one step, for an absolute $c>0$. A root is a positive integer with no positive predecessor. Continue iterating even through palindromes.

The [five-eighths proof](decimal-renewal.md) uses the same minimum window length at every earlier width. Here a shorter window can count near the middle of the range. The [next proof](decimal-lifespan.md) uses the survival of individual runs to reach **25/39**.

## 1. Integer test

Write $T$ for one addition and $x_t=T^t(x)$. Take $x>0$ with at least $2N+2$ digits and $14\le K<N$. Suppose

```math
(128K)^{12}(K-13)^7 < (3N)^{12}.
```

For some $t\le10N+2$, at least $2^{K-3}$ distinct nonpalindromic roots $y$ have the width of $x_t$ and satisfy $T(y)=x_{t+1}$. In [Lean](../formal/DecimalRadii.lean) one may take $K=s^{12}$ and $N=43s^{19}$ for every integer $s\ge2$. If $x$ avoids palindromes at all positive times, each such root avoids them from time zero. The existence of a decimal orbit with this property is open.

## 2. How far back can a shorter window reach?

Use the [same count](decimal-renewal.md) on the outer $N$ opposite pairs over $10N$ steps. An active pair has sum between 1 and 17. A window is born when its positions are all active on the source row and have a common sum of 0 or 18 on the next row. Write $C_i$ for the total births of length $11+i$, $J_i=C_i-C_{i+1}$ for those beginning a run, and $F(k)=\sum_{i<k}C_i$.

Set $R_i=\lceil3i/7\rceil$. A birth at columns $[a,b]$ can mark columns on an earlier row whose width is smaller than the source width by $h$, where $1\le h\le R_k$. Use the inclusive interval

```math
a+\lfloor2h/3\rfloor+2\le j\le b-\lfloor5h/3\rfloor-5.
```

We allow any $i\le k$ with **$R_i+h\ge R_k$**. Indeed, two sources claiming the same cell would differ by at most $R_k-h$ gains after the earlier source. Its run must survive far enough to meet the later all-active window. The [exclusion argument](../formal/CrowdSurvival.lean) uses the length of the earlier run only. Thus [distinct source times never share a mark](../formal/CrowdAllocation.lean). Within a single source row count the union.

## 3. An integer pairing

Let $S$ count the marks. Give each distance seven copies, then assign three copies of each $s=0,\ldots,k-1$ using the indices below for $0\le j<3k$.

```math
h=1+\lfloor j/7\rfloor,\qquad s=\lfloor j/3\rfloor,\qquad i=\max(s,k-s).
```

These choices [fit both margins](../formal/CrowdRadii.lean) and leave at least $i-s$ extra columns for each first window. Put $B_s=C_i+(i-s)J_i$. Then $7S\ge3\sum_{s<k}B_s$. Set $m=\lfloor k/2\rfloor$ and $a=k-m$. Pair $s=m-r-1$ with $s=a+r$ for $0\le r<m$. The pair pays at least

```math
2C_{a+r+1}+2(r+1)J_{a+r+1}.
```

[Summing these pairs](../formal/CrowdPairing.lean) gives $4(F(k+1)-F(a+1))-2mC_{k+1}$. Keeping the term $C_k$ in $F(k+1)$ saves four units of slope. For $k\ge4$ this yields

```math
12F(k)\le7S+12F(a+1)+3(k-4)C_k.
```

Suppose every row has at most $K$ active columns in this range. Let $G$ count width gains, and set $Y(k)=F(k)+12GK$. The [previous upper estimate](decimal-renewal.md) still holds because only the required margins and the time horizon enter the proof. Combining the bounds gives

```math
69Y(k)\le48Y(a+1)+49Y(R_k)+12(k-4)C_k.
```

## 4. The maximum and the endpoint

Maximize $Y(k)^{12}/(k-3)^7$ on $4\le k\le K-10$. If $k\ge8$, then $2(a+1-3)\le k-3$ and $7(R_k-3)\le3(k-3)$. The two smaller values of $Y$ are bounded above by $0.6675Y(k)$ and $0.6101Y(k)$. Each decimal is an exact rational rounded upward.

For $u=k-3$, the right neighbor and the [polynomial inequality](../formal/CrowdTwelfth.lean) $(12u+7)^{12}\ge12^{12}u^5(u+1)^7$ imply $12uC_k\le7Y(k)$. At the last scale $C_{K-10}=0$, so the same bound applies. But $48\cdot6675+49\cdot6101+70000=689349<690000$. This contradicts the recurrence. The [maximum](../formal/CrowdCrest.lean) is therefore attained at a scale from four through seven.

Now $Y(k)\le(12+5k)GK$ bounds these four cases. Applying the resulting maximum bound at $K-10$ and using $3GN\le4Y(K-10)$ contradicts the integer test. The [root construction](decimal-roots.md) uses at most two additional steps.

## 5. Verification

[Python](../scripts/decimal_radii.py) counts both sets of marks on [eight orbits](../results/decimal_radii.json). The [Lean and Nanoda report](../results/decimal_radii_lean.json) lists the exported statements and the modified proof used to test rejection.

```sh
python3 -I -B scripts/decimal_radii.py
python3 -B -m unittest tests.test_decimal_radii
python3 -I -B scripts/decimal_radii.py --lean
```
