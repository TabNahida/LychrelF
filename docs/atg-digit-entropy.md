# Entropy of a typical carry cut in the digit-pair alphabet

**English** · [简体中文](atg-digit-entropy.zh-CN.md) · [Topic index](topics.md)

## 1. Statement

In the [full-table approximation theorem](atg-entropy.md) the
relevant entropy is that of the stationary state at a cut. Let
$H_m^{\mathrm{pair}}$ and $H_m^{\mathrm{sum}}$ refer respectively to ordered
digit pairs and to their sums in base $2^m$. We prove
```math
\boxed{\displaystyle
H_m^{\mathrm{pair}}=H_m^{\mathrm{sum}}+O(\ln(m+1))
      = m+\frac{(\ln m)^2}{4\ln 2}+O(\ln(m+1)).} \qquad\text{(1)}
```
The logarithms in entropy are binary. The natural logarithm is
written $\ln$. This result uses no external tensor theorem.
The two alphabets can give different stationary distributions.
In particular a label near the central sum has exponentially
more realizations in $m$ than an extreme sum.

## 2. An ordered set and a binary word

Use the [carry graph](power-of-two-preimages.md#4-a-tree-with-a-carried-binary-word).
Write $`e\subseteq[1,m]`$ for the support of $E$ in the basis
of prefix masks $P_j$. Let $f(E)$ be the xor of destination
masks on the unique tree path up from the empty mask to $E$.
Write $z$ for the prefix-basis coordinates of $c+f(E)$, with
addition over the field of two elements. In these coordinates
the unweighted forward matrix $T$ has three kinds of moves.

* Add $`j>\max e`$, leaving $z$ unchanged. Use $\max\varnothing=0$.
* Remove $j=\max e$ if nonempty, flipping bit $j$ of $z$.
* Stay still when $e$ is empty.

Indeed, adding a new largest index toggles both $c$ and $f(E)$
by the destination mask. On removing it the two toggles differ
by $P_j$. The set projection is the undirected binomial tree
with its single root loop.

Let $\rho_0=1$, $`\rho_j-\rho_j^{-1}=\rho_{j-1}`$ with $`\rho_j>0`$,
and write $\rho=\rho_m$. On the full graph both left and right
Perron vectors of $T$ are proportional to
```math
\prod_{j\in e}\rho_j^{-1}.
```
Indeed the tree eigenvector lifts since each oriented move is
a permutation of $z$. Thus in the sum alphabet $z$ is uniform
and the bits of $e$ are independent, with probabilities
$`p_j=1/(1+\rho_j^2)`$. Writing $h_2$ for binary entropy,
```math
H_m^{\mathrm{sum}}=m+\sum_{j=1}^m h_2(p_j).
```
The [tree recurrence](power-of-two-preimages.md#4-a-tree-with-a-carried-binary-word)
gives $\rho_j^2=2j+O(\ln(j+1))$. In particular
$p_j=1/(2j)+O(\ln(j+1)/j^2)$. Summing
$`h_2(p_j)=p_j\log_2(1/p_j)+O(p_j)`$ gives the second equality
of (1).

## 3. A small quadratic defect for the weighted chain

Let $W,\lambda,R,L,\pi$ now be for the ordered digit pairs.
Put $`v_i=\sqrt{\pi_i}`$ so $`\|v\|_2=1`$.
Although $W$ need not be symmetric, we have
```math
v^\top T v\ \ge\ \lambda/b.
```
Indeed $T\ge W/b$ entrywise. For the stationary Markov matrix
$`P_{ij}=W_{ij}R_j/(\lambda R_i)`$ put $`a_i=v_i/R_i`$.
Then $`(Tv)_i/v_i\ge(\lambda/b)\sum_jP_{ij}a_j/a_i`$.
Take logs, use concavity, and average with $\pi_i$. The two
averages of $\ln a_i$ cancel by stationarity. Another application
of concavity gives the displayed bound.

Let $V_j$ flip bit $j$ of the $z$ argument of a function. For
$`e\subseteq[1,j-1]`$ write $v_0=v(e,z)$ and $`v_1=v(e\cup\{j\},z)`$.
Define
```math
D_j=\frac{1}{2\rho_j}\sum_{e\subseteq[1,j-1],\,z}
      \left((v_0-\rho_jv_1)^2+((V_j v_0)-\rho_jv_1)^2\right).
```
Then
```math
D:=\rho-v^\top T v=\sum_{j=1}^m D_j,\qquad
                    \rho D=O(\ln(m+1)). \qquad\text{(2)}
```
For the identity, the cross terms are the upward and downward
arcs. At a nonempty set of maximum $k$ the squared coefficient
is $`\rho_k+\sum_{j>k}1/\rho_j=\rho`$. At the empty set it is
$\rho-1$, accounting for the loop. For the bound use
$0\le D\le\rho-\lambda/b$ and the
[weighted growth theorem](power-of-two-preimages.md#5-matching-the-leading-constant),
which gives $\lambda^2/b^2=2m+O(\ln(m+1))$.

## 4. Control on dyadic bands

This step allows errors at different heights without paying for
the number of coordinates in the entire graph. For $1\le t\le m$
let
```math
g_t(e,z)=v(e\cap[1,t],z)\prod_{i\in e,\,i>t}\rho_i^{-1},
\qquad K_t=\prod_{i>t}(1+\rho_i^{-2})\le \rho/\rho_t .
```
The inequality follows by telescoping
$`1+\rho_i^{-2}\le(1-\rho_i^{-2})^{-1}=\rho_i/\rho_{i-1}`$.
Write $\sum_t'$ for $t=1,2,4,\ldots$ strictly below $m$.
We claim
```math
\sum_t' t\,\|v-g_t\|_2^2=O(\rho D). \qquad\text{(3)}
```

Fix $t$ and $u=\min(2t,m)$. Restrict $`h=g_u-g_t`$ temporarily
to $`e\subseteq[1,u]`$. There $g_u=v$, and $h$ vanishes on
$`e\subseteq[1,t]`$. If $\hat e$ removes the largest index,
```math
\sum_{j=t+1}^u \rho_j\!
 \sum_{\max e=j,\,z}
     (h(e,z)-h(\hat e,z)/\rho_j)^2
\ \le\ 2\sum_{j=t+1}^u D_j .
```
Indeed the $g_t$ contributions in each square cancel. Expand the
left side. The diagonal is $\rho_u$ wherever $h$ is nonzero.
For each fixed $z$ and low subset, the cross terms are minus the
quadratic form of the tree on the $u-t$ upper coordinates with
the root value zero. Its largest eigenvalue is at most
$\rho_{u-t}$. Consequently the left side is at least
$`(\rho_u-\rho_{u-t})\|h_{\mathrm{restricted}}\|_2^2`$.
The gap is at least $t/\rho_u$, by summing the last $t$
increments of the recurrence. Extending back to all $e$ multiplies
the squared norm by $K_u$. We obtain
```math
t\|g_u-g_t\|_2^2\le 2\rho\sum_{j=t+1}^u D_j.
```
The bands on the right are disjoint. Since $g_m=v$, write
$v-g_t$ as the telescoping sum of all subsequent differences
starting at $t$. After multiplication by $\sqrt t$, the coefficients
on the corresponding weighted differences are $2^{-a/2}$ at
distance $a$. The triangle inequality in the direct sum of the
Euclidean spaces bounds the squared norm by the sum of the
squared weighted differences times $(1-2^{-1/2})^{-2}$.
This proves (3).

## 5. Conditional entropy of the carried bits

For $`t<j\le u`$ the defining squares of $D_j$ include both
comparisons for every $`e\subseteq[1,t]`$. Subtract these two
comparisons, use $(x-y)^2\le2x^2+2y^2$, then extend to all sets.
This gives
```math
\|(I-V_j)g_t\|_2^2\le4K_t\rho_j D_j\le C\rho D_j,
```
since $`\rho_{2t}/\rho_t`$ is bounded. The norm of $I-V_j$ is at
most two. Summing first in each band and then using (2) and (3),
and allowing a constant for bit 1, gives
```math
\sum_{j=1}^m\|(I-V_j)v\|_2^2=O(\ln(m+1)).
```
For a bit of conditional probability $p$ its entropy deficit
satisfies
```math
1-h_2(p)\le(2p-1)^2/\ln 2
         \le 2(\sqrt p-\sqrt{1-p})^2/\ln 2.
```
The first inequality follows from $\ln x\le x-1$. Condition a
bit on $e$ and all other bits of $z$, then average. The last
display bounds this conditional deficit by the corresponding
squared norm times a constant. By the chain rule and reduction
of entropy under conditioning,
```math
H(z\mid e)=m-O(\ln(m+1)). \qquad\text{(4)}
```

## 6. Entropy of the ordered subset

Here is the finite continuity estimate used in this step.
For distributions $p,q$ on $N$ outcomes with $`q>0`$, put
$`\delta=\|\sqrt p-\sqrt q\|_2`$ and $S=-\log_2 q$.
With an absolute constant $C$,
```math
\begin{aligned}
-2\delta\sqrt{\mathbb E_q S^2}-C
&\le H(p)-H(q)\\
&\le 2\delta\sqrt{\mathbb E_q S^2}
      + C\delta+\delta^2\log_2(N/\delta^2).
\end{aligned} \qquad\text{(5)}
```
Use the continuous value at $\delta=0$. For the lower bound
put $`\mu_i=\min(p_i,q_i)`$ with mass $M$. Concavity gives
$`H(p)\ge\sum_i\mu_i S_i+M\log_2 M`$.
Apply Cauchy-Schwarz to the loss using
$`q_i-\mu_i\le2\sqrt{q_i}|\sqrt{q_i}-\sqrt{p_i}|`$.
For the upper bound, at $`p_i<q_i`$ the entropy increase is at most
$`(q_i-p_i)/\ln2`$. At $`p_i>q_i`$ put $`a_i=\sqrt{p_i}-\sqrt{q_i}`$.
The increase is at most
```math
(p_i-q_i)\log_2(1/p_i)
\le 2a_i\sqrt{q_i}S_i+a_i^2\log_2(1/a_i^2).
```
The squared differences at all coordinates have sum $\delta^2$
and each is at most one. Their entropy sum is at most
$\delta^2\log_2(N/\delta^2)$. This proves (5).

The distribution proportional to $g_t^2$ gives the independent
probabilities $p_j$ on the indices above $t$. For any marginal
of those indices the distance in (5) from the actual marginal
is at most $`2\|v-g_t\|_2`$. Normalizing $g_t$ costs at most a
second copy of this norm and marginalizing contracts the distance
by the reverse triangle inequality on each fiber.

On the band $`(t,u]`$ the independent distribution has
$\sqrt{\mathbb E S^2}=O(\ln(2t))$. Indeed the bit surprises
are independent, $\sum p_j=O(1)$ there, and
$`\log_2(1/p_j)=O(\ln(2t))`$. By subadditivity of entropy and
the upper bound in (5), the total excess over the independent
entropy is at most
```math
O(1)+\sum_t' O\left(1+\delta_t\ln(2t)+t\delta_t^2\right)
                      =O(\ln(m+1)).
```
Here $\delta_t$ is the marginal distance in that band. Use (3)
and Cauchy-Schwarz with $\sum_t'\ln^2(2t)/t=O(1)$.
Bit 1 contributes at most a constant.

For a lower bound take one dyadic $t$ comparable to $(\ln m)^3$
for large $m$. On all indices above $t$ together, (3) gives
$\delta=O(1/\ln m)$ and the independent distribution has
$\sqrt{\mathbb E S^2}=O((\ln m)^2)$ by summing the band bounds.
The lower bound in (5) therefore loses $O(\ln m)$. Discarding
the first $t$ indices loses only $O((\ln\ln m)^2)$ in the
independent expression. We have proved
```math
H(e)=\sum_{j=1}^m h_2(p_j)+O(\ln(m+1)).
```
Combining this with (4) completes the proof of (1).

## 7. Computation

The [numerical report](../results/atg_entropy.json) evaluates
the stationary entropy in bits per cut. The last column is the
logarithm of the saturated exact rank.

| $m$ | $b$ | Sums | Ordered pairs | Exact |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 1.850490 | 1.600876 | 2 |
| 2 | 4 | 3.542494 | 2.667092 | 4 |
| 3 | 8 | 5.122310 | 3.707358 | 6 |
| 5 | 32 | 8.060983 | 6.007130 | 10 |
| 8 | 256 | 12.135523 | 9.429667 | 16 |
| 10 | 1,024 | 14.715517 | 11.707716 | 20 |

Run the [same checks](atg-entropy.md#5-finite-checks) as for
the balancing step. The C++ code uses the involution
$(e,z)\mapsto(e,z+e)$ to obtain the left vector. It tests the
reversal of every weighted edge through $m=10$. It checks the
energy expansion and the dyadic bounds numerically on both
stationary square roots and on an unrelated test vector. Python
reconstructs the sum-alphabet formula through $m=10$ and separately
iterates both transposes in the raw coordinates for ordered pairs
through $m=5$. These numerical values are diagnostics. The proof of
the asymptotic law uses none of the displayed approximations.
