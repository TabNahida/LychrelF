# Complete ancestor counts in power-of-two bases

**English** · [简体中文](power-roots.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In every base $b=2^m$ with $m\ge2$, for every $D\ge23$ there is a strict Lychrel number $y$ of exactly $D$ digits for which the number of positive integers ever reaching it in a positive number of additions is exactly

```math
k=\left\lfloor\frac{D-23}{2}\right\rfloor,\qquad h=b/2,\qquad
N=\begin{cases}
(b-1)h^4 b^k & D\ \text{odd},\\
2(b-1)h^4 b^k & D\ \text{even}.
\end{cases}
```

All $N$ ancestors have $D$ digits. Each is a strict Lychrel number, has no predecessor and reaches $y$ in **one** addition. The reachable set counted in reverse, including $y$, has size $N+1$. The [Lean theorem](../formal/RootCount.lean) covers every exponent and length above. For binary the [separate construction](root-images.md) covers every input length from 25, with targets one digit longer.

In base four these are four examples. Strings in the last column use base four. Counts are decimal.

| $D$ | $N$ | $y$ |
|---:|---:|---|
| 23 | 48 | `11321111123121220023201` |
| 24 | 96 | `113211111232221220023201` |
| 25 | 192 | `1132111112031231220023201` |
| 26 | 384 | `11321111120322231220023201` |

## 1. Constructing every ancestor

Write $M=b-1$. Specify an input by the sums of opposite digits, from the outside in. Begin with the ten sums below.

```math
1,\ 0,\ 2M,\ 2M,\ h-1,\ 0,\ b,\ 3h-1,\ h-1,\ h-1 .
```

Append $k$ copies of $M$ and one copy of $2M$. For odd length put the digit $b-2$ in the center. For even length add a final pair of sum $2b-3$ instead.

Split each sum into two digits. The first pair must be $(1,0)$ because the leading digit is positive. For every other pair of sum $q$ there are $b-|M-q|$ ordered splits. The ten initial pairs contribute $(b-1)h^4$ choices in all. Each copy of $M$ multiplies this by $b$ and the extra even-length pair contributes a factor of two.

The sum list and center determine the result of one addition. Conversely, [at fixed width this result determines the entire list](quinary-fibers.md). Thus the product counts all inputs of this width exactly.

## 2. Excluding every other ancestor

Only the first six sums are needed for this part. The same argument works for any base with $2\le h<b$. The ordinary column equations use a sum $q$ and two incoming carry bits. Use $u,U$ for the high carry at the outer and inner cuts and $c,C$ for the low carry there. The two low and high output digits are

```math
q+c-bC,\qquad q+U-bu .
```

**The target has no shorter input.** The first six sums force no growth. The first five high digits of $y$ are $1,1,M,b-2,h-1$ and its first four low digits, from the units upward, are $1,0,b-2,M$. Suppose a shorter input reaches $y$. It must grow, so the leading 1 comes from the final carry. The first three sums of this hypothetical input are then forced to be $b+1,M,b-3$. After them $u=1$ and $c=0$. The next low digit $M$ forces $q=M$. Its high output can only be zero, contradicting $h-1>0$.

**None of the inputs has a predecessor.** An input starts with 1 and ends in zero. If it were itself an output it would have to come from a growing addition. The first four sums of this still earlier number would be $b,M,b-2,M$. The fourth high output is zero, leaving the whole sum $h-1$ to the low digit at that depth. The next high digit is zero as well, since the next opposite sum is zero. Entering that column with $u=1,c=0$ would require $q=b+h-1$ and $q\le b$ at the same time. The [column proof](../formal/PowerRoots.lean) gives the detail, including the shift of one position when an addition grows.

## 3. Joining a palindrome-free family

Use the [power-of-two family](power-of-two-family.md), starting at $A_{k+9}$ for odd lengths and $D_{k+9}$ for even lengths. Replace the first eight pairs just inside the outer two pairs by the eight specified nontrivial positions in section 1. From step 1 to step $m$ the sums at those eight positions are

```math
(2b-1-2^j,\ 2b-1-2^j,\ M,\ 2^j-1,\ 2^j-1,\ M,\ M,\ M)
\qquad(1\le j\le m).
```

To check the formula, add on this strip with incoming low carry zero and incoming high carry one. Sweep from each end in the direction of addition. The outgoing low and high carries are again zero and one. The first step gives the formula for $j=1$, and each further step doubles $2^j$ until it equals $b$. During this interval the rest of the digits follow the usual family. At step $m$ every inserted sum is $M$. One further addition reaches $D_{k+9}$ in the odd case or $A_{k+10}$ in the even case. The first two pairs exclude palindromes before that join. [Lean verifies the identities and the join](../formal/RootStrips.lean).

The counts grow like $b^{D/2}$ up to constants depending on the base. A given target has at most two input widths and at most $b$ choices per pair, so this exponent is optimal for depth one. The initial width 23 is a sufficient condition. We have not proved that it is necessary.

## 4. More than one target

Replace the $k$ neutral pairs by any length-$k$ return in the [binomial tree construction](power-of-two-preimages.md). Its boundary carries agree with the eight fixed pairs. Both strips become neutral at step $m$. The exclusion proof only needs the first six sums, which are unchanged.

Consequently the number of different targets so obtained is $\Theta_m(\rho_m^k)$ and the total number of their ancestors is $\Theta_m(\lambda_m^k)$. Here $\lambda_m$ is the weighted growth factor of the tree. If all weights are set to one, every tree walk lifts uniquely from a given carry state. Lifting the positive eigenvector of the tree therefore gives the same eigenvalue in the full graph. The root loop and strong connectivity give the stated order of growth for returns. Different sum lists give different first images.

```math
\rho_0=1,\qquad \rho_j-\rho_j^{-1}=\rho_{j-1},\qquad
\rho_m\sim\sqrt{2m},\qquad \lambda_m\sim 2^m\sqrt{2m}.
```

The last two equivalences are for $m\to\infty$. This tree extension uses the separate analytic argument. The [dual-kernel report](../results/power_roots_lean.json) concerns the single target and all its ancestors at every width.

## 5. Verification

The first command checks [270 inputs](../results/power_roots.json) by ordinary integer addition. The second prints the smallest ancestor of the first target in the table. Indices start at zero. The last rebuilds the Lean proofs, replays the export with two kernels and tests a corrupted proof.

```sh
python3 -B -I scripts/power_roots.py
python3 -B -I scripts/power_roots.py --base 4 --digits 23 --index 0
python3 -B -I scripts/power_roots.py --lean
```
