# Real decimal inputs that separate old and new carry tests

**English** · [简体中文](decimal-packed.zh-CN.md) · [Topic index](topics.md)

Two actual **202-digit** inputs, and a single **1,850-digit** input with ten distinct readings, realize the obstruction in the [neutral history theorem](decimal-hidden.md). All claims here concern 106 consecutive additions. The construction in Section 3 increases the starting width while keeping that time horizon fixed.

## 1. Only two differences in 106 additions

Use the two starts in [the integer report](../results/decimal_signal.json), fields `examples[0].start` and `examples[1].start`. Each follows two copies of the [growth word](decimal-projection.md). Within either integer, the adjacent cuts 79 and 80 have the same neutral value $(d_i s_i-1,s_i)$ throughout. The two integers disagree at exactly two times, indexed from zero.

| Time | First input | Second input |
|---:|---:|---:|
| 51 | 0 | 1 |
| 104 | 1 | 0 |

Neither integer is palindromic at any time from 0 to 106. Using a cut from one as the left boundary of a column and a cut from the other as the right boundary gives an impossible join. Nevertheless the closed linear congruence modulo $m$ has a solution exactly when $m$ is coprime to

```math
K_1=A+B=15155711886317549045483253.
```

This includes every power of the 53-step determinant $C(A-B)$. [Lean checks](../formal/DecimalCross.lean) both input trajectories, the mismatch positions, the failure to join and the exact condition for every modulus. Its [pulse identity](../formal/SignalPulse.lean) also supplies the input for the [SAC calculation](decimal-synthetic.md).

## 2. Ten readings within one integer

The field `common_input.start` holds a single integer. Read cuts $j,j+1$ at the ten depths $j=90+90i$ for $0\le i<10$. Each of the ten binary histories consists of a 53-bit word followed by its bitwise complement. The first halves are distinct. All 45 crossed joins are impossible, and all pass every modulus coprime to $K_1$.

Let $S$ be the [weighted difference](decimal-projection.md) $\sum_i w_i d_i(s_i-t_i)$ in the first half. The projection of the two halves onto the new component is a unit times $S$ modulo $K_1$. The second half contributes the negative of the first. The [integer verifier](../scripts/decimal_signal.py) also constructs the closed path after multiplying the forcing by $K_1$, starting at $-11S/C$. Thus no other component is present. Exactly 32 differences have additive order $K_1$ and the other 13 have order $K_1/3$.

To reconstruct the starts, take 500 digits from each end of [the long input](../results/decimal_55143.txt), concatenate them, and add the reversal 47 times. Keep the outer $d$ digits on each side. Code each letter of a short word by A for 0 through S for 18, giving a vector $q$. For each word append the following list of pair sums in order from outside to inside.

```math
18^{[R]},\quad 18-\mathrm{reverse}(q),\quad 9^{[L]},\quad q,\quad 0^{[R]} .
```

Brackets denote repetitions. Split each sum $v$ as $\min(9,v)$ on the high side and $\max(0,v-9)$ on the low side. Reverse the order of the low digits when writing the integer. The short words are recorded in the `sums` fields.

| Input | $d$ | $R$ | $L$ | Words |
|---|---:|---:|---:|---|
| Two separate examples | 18 | 5 | 43 | One 15-letter word each |
| Ten readings | 25 | 3 | 44 | All ten 20-letter words |
| Source for repeated pieces | 25 | 69 | 44 | All ten, then the first again |

## 3. Exponentially many starts with a fixed horizon

The last row of the table gives a 4,934-digit source. In **each** of its 106 additions the eleven cuts $80+222i$ for $0\le i\le10$ are identical to one another. Their common value may vary in time. The ten intervening strips contain 222 opposing pairs each. The two neutral cuts in each strip occur at offsets 76 and 77.

Keep the outside 80 pairs and the central substring of each row. Choose an ordered list of $r$ strips, allowing repetitions, and use the same list at every time, reversing the order on the low side. The input width is $494+444r$. This gives exactly the predicted 106 additions for **every** list.

To prove this, apply the two cut equations within a row. At either end of each piece the prescribed high offset and low carry match the neighboring piece. The high-prefix equation propagates from outside to inside, as does the low carry. The untouched middle has the original incoming values and original digits, so the addition there is unchanged, including growth. More explicitly, if $p$ pairs are outside the middle, let $U$ be the sum of their two outer strings in high-end order, $V$ their sum in low-end order, and $M$ the sum of the middle and its fixed-width reversal of width $k$. The whole addition is

```math
U10^{p+k}+M10^p+V
=H10^{p+k+\epsilon}+(a10^k+M+c)10^p+L .
```

Here $H,L$ are the prescribed output ends of width $p$, $U=10^\epsilon H+a$, $V=c10^p+L$, and $\epsilon$ is the growth bit. The bracketed middle stays the same, with its original width $k+\epsilon$ including leading zeros. Induction proves the claim. Every row through step 106 already has unequal ends within eight digits.

There are $10^r$ distinct lists, still distinct at every step through 106 since the ten segments remain pairwise different in every row. In the input only, each pair of sum $v$ can split in $10-|9-v|$ ways without changing the first image. The ten initial sum profiles are distinct. Summing the products of these counts over the ten strips gives

```math
D_*=247081091446892509941102280704\cdot10^{46}.
```

Thus with this fixed exterior, middle and menu of pieces we obtain $D_*^r$ distinct nonpalindromic starts and $10^r$ distinct first images. This is a count for this construction only.

## 4. The least extra divisor in the flip model

Restrict to 106-step histories satisfying the [growth flip condition](decimal-hidden.md). Suppose the closed congruence already passes modulo $mN_1$. Among positive divisors $p$ of $K_1$, the least one making the test modulo $mpN_1$ exact is

| $m$ | Least $p$ |
|---:|---:|
| 2 | 668,614,917 |
| 4 | 222,871,639 |
| 8 | 222,871,639 |

This is a finite computation for an abstract class. The smaller-divisor counterexamples are not claimed to come from whole decimal integers.

**Reduction.** Write $S_1,S_2$ for the weighted differences in the two halves. The old odd test gives $S_1+S_2=0\bmod N_1$. Since both are multiples of $5C$ and $|S_i|<5CN_1/2$, their sum is exactly zero. At any divisor of $K_1$ the closed test then amounts to $S_1=0\bmod p$. All factors removed here are units at the respective odd moduli, and the endpoint equation suffices there because every $d_i$ is invertible. If $S_1=0$ in the integers, both halves agree by the exact odd test.

Split each half into 32 groups ending in one flat step. Within a group the signed difference alternates. Modulo two, a flat step immediately before growth must have zero difference. This leaves 16 groups, starting at the following phases.

```text
4 11 16 18 20 22 28 31 34 38 39 41 45 47 50 51
```

**Exhaustion.** Trial division verifies $K_1=3\cdot39607\cdot222871639\cdot572306041687$ with all four factors prime. [C++](../scripts/decimal_signal.cpp) checks all $3^{16}=43046721$ first-half choices. [Python](../scripts/decimal_signal.py) independently joins two tables of $3^8$ entries using modular sums. For the third prime the only solutions are zero and the first pattern below with either sign. For the fourth prime there is only zero. The patterns specify the first difference of each of the 32 groups.

```text
00+000+00--0-000000-0+--00-0--00
00-000-00--0--000+0+0+0-0+-0+0-0
```

The first pattern has $\gcd(S_1,K_1)=222871639$. It admits a closed path modulo two when followed by its negative, but no open path even through the first half modulo four. The second has $\gcd(S_1,K_1)=118821=3\cdot39607$ and admits the closed path modulo eight. To realize either pattern by two flip histories, choose the first bit pair in each group according to its signed difference, flip through the group, and complement both histories on the second half. These witnesses exclude every smaller divisor in the table.

## 5. Reproduction and scope

```bash
python3 scripts/decimal_signal.py
xmake -b decimal_signal
python3 scripts/decimal_signal.py --native build/native/decimal_signal
python3 -m unittest tests.test_decimal_signal
python3 scripts/decimal_signal.py --lean
```

Optional discovery runs require CUDA. They sample deterministic keys, then replay every retained candidate with scalar C++ and compare the selected examples against decimal integer addition. A search miss is not used as a proof.

```bash
xmake -b cuda_signal
python3 scripts/decimal_signal.py --cuda build/native/cuda_signal
```

The [Lean export](../results/decimal_signal_lean.json) covers the two-input theorem, the general ambiguity bounds and the infinite column and full-orbit criteria. The ten-history construction, its strip counts and the least-divisor computation above have separate arithmetic checks.
