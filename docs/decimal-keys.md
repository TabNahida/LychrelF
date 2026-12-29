# How many decimal starts can merge in two steps?

**English** · [简体中文](decimal-keys.zh-CN.md) · [Topic index](topics.md)

Write $T(x)$ for the sum of $x$ and its unpadded decimal reversal. Fix a width $w\ge2$ and a target $z$. Count the positive $w$-digit integers $x$ for which $y=T(x)$ **gains a digit** and $T(y)=z$. There is no restriction on the second addition. Let $r=\lfloor w/2\rfloor$ and $m=r-1$.

**The maximum over all targets is exactly** $9\cdot11^m$. The same maximum can be achieved while guaranteeing a long interval without a palindrome. Among the starts in our construction, at most $3^m+4^m$ are palindromes or have a positive predecessor.

At width four take outside sum 10 and inner sum 1 or 10. The two first images `10120` and `11110` both reach `12221`. This accounts for all 99 starts in this class.
## 1. The carry identity

At depth $i$, count from zero at both ends. Let $H_i,L_i$ be the high and low digits of $x$ and $q_i=H_i+L_i$. Write $p_i$ for the analogous sum for $y$. Write $U_i$ for the carry out of the high column towards the front and $C_i$ for the carry into the low column. Thus $U_0=1$ and $C_0=0$.

The width of $y$ and the digits of $z$ determine all $p_i$. Indeed, the outer carries in the second addition are known. Subtracting the two column equations then determines the next two bits uniquely, since one has coefficient ten and the other coefficient one. Repeat inwards.

Set $t_i$ equal to the high digit of $y$ at depth $i$, minus $U_i$, plus $C_i$. Then $t_0=0$. The ordinary addition columns give

```math
t_{i+1}=q_i-10U_i+C_{i+1},\qquad
p_i=t_i+t_{i+1}+11(U_i-C_{i+1}).
```

If $U_i=C_{i+1}$ then $t_{i+1}=p_i-t_i$ lies between 0 and 9. Otherwise $q_i=9$. The differences $p_i-t_i=10,-1$ force $t_{i+1}=-1,10$ respectively. So the whole sequence is determined, including the two exceptional cases. The [Lean proof](../formal/KeyTransfer.lean) stores $t_i+1$ to keep all values natural.

## 2. Eleven choices per inner pair

At any paired position $q_i-9U_i$ is fixed. If two starts have the same symbol $H_i+U_i$ then their low digits differ by ten times the difference in $U_i$. Decimal digits cannot differ by ten. So the symbol determines both digits and has only eleven values. At the outside the leading digit alone suffices, with nine choices. A single central digit is forced, since two possible sums differing by nine cannot both be even. This proves the [upper bound](../formal/KeyUpper.lean).

For equality choose a symmetric string $f_0,\ldots,f_{w-1}$ in the range 1 through 8 with $f_0=1$. Set $q_0=10$. For each $1\le i<r$ choose $q_i=f_i$ or $f_i+9$ independently. At a single middle position choose the even option. Split each pair arbitrarily into two digits, with no leading zero. The inner choices give $(f_i+1)+(10-f_i)=11$ splits. None of these sums equals nine, so each column determines its own outgoing carry.

The resulting sums on $y$ satisfy

```math
p_0=p_w=1,\qquad p_i=f_{i-1}+f_i\quad(1\le i<w).
```

All splits give the same $z$. Distinct strings give distinct targets by recovery of the $t_i$. The [construction and converse](../formal/KeyFamily.lean) enumerate the **entire** class for that target. This leaves $2^m$ possible first images, one for each sequence of input sums.

## 3. Roots and the first palindrome

A root here is a nonpalindromic positive integer with no positive parent under $T$. A palindrome or a start with a same-width parent must begin with 5. At each inner pair the high and low digits differ by at most one modulo ten. A difference of nine would give the excluded sum nine. The ordinary difference therefore has three choices, and its parity fixes the sum. This accounts for at most $3^m$ starts.

A parent one digit shorter forces a leading 1. Now $H_i$ differs from $L_{i-1}$ by at most one modulo ten. These three high-digit choices give at most four pairs, since only $H_i=f_i$ allows both low digits 0 and 9. The [two counts](../formal/KeyCount.lean) cover every possible failure to be a root.

For $w\ge14$ take labels 1, 8, 8, 1 from each end and alternate 4 and 5 inwards, ending with 4 at the innermost pair. A central singleton gets 5. Then $p_2=16$ and a run of nines starting at $p_5$ has length

```math
L=\begin{cases}
w-9 & (w \bmod 2=1),\\
w/2-5 & (w \bmod 2=0).
\end{cases}
```

If $s\ge0$ is an integer with $45s+332\le61L$, the [run estimate](decimal-typical.md) excludes palindromes from step 1 through step $s+3$. The roots also pass step zero. At width 100,001 this proves avoidance through **135,540**. The class size has 52,070 decimal digits and the fraction excluded from the root guarantee is below $10^{-21967}$.

The CPU and CUDA implementations agreed on the full transcript for address 1 through **one million** additions. The final width was 513,937. Every start in the class shares the orbit from step two. This extends the finite check to all of them at positive times. It does not settle infinite avoidance.

## 4. Reproduction

[Main theorem](../formal/DecimalKeys.lean) · [Proof replay](../results/decimal_keys_lean.json) · [Counts and digests](../results/decimal_keys.json) · [Generator](../scripts/decimal_keys.py)

The short check enumerates widths two through five. Use `--long` for a fresh CPU run or `--cuda` to compare both devices. The [proof tools](../scripts/proof_replay.py) check the universal results separately.

```sh
python3 -B -m unittest tests.test_decimal_keys
python3 -I -B scripts/decimal_keys.py --lean
xmake -b decimal_orbit
xmake -b cuda_orbit
python3 -I -B scripts/decimal_keys.py --cuda
```
