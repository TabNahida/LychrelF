# Closing two carry fronts with one middle digit

**English** · [简体中文](spacing-middle.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** This completes the [optimal spacing construction](spacing-construction.md). Fix the schedule and the first $d$ layers of slopes from that page. We choose the remaining high carries, then the base residue, then actual digits. The same choice works for every base $b$ in that residue above the following sufficient threshold.

```math
b\ge 2^{p+d+12}p(p+1)D.
```

## 1. The middle in normalized coordinates

Between the two ends, start with the single real digit $\xi\in[0,1)$. At each addition take the fractional parts of all opposite sums in this middle word. The integer part of the first sum predicts the carry into the high end. A growth in group $i$ also prepends $y_{d,i}$ to the middle, where $i$ labels the growth that starts that group. The growth ending group $i-1$ is the same event.

Before taking the fractional part, each sum at step $t+1$ is congruent modulo one to $a\xi+c$ with $1\le a\le2^{t+1}$. Initially the coefficient is two. Only a newly prepended high digit has coefficient zero, and its low partner has positive coefficient. This proves the bounds by induction. At most $N=p(p+1)$ sums need checking through the full turn.

Set $\delta=1/(32N)$. On a grid $\xi=k/B$ with $B>32N\cdot 2^p$, a given affine sum is within distance less than $\delta$ of an integer at a fraction at most $2\delta+2a/B$ of the grid points. Indeed the orbit is equally spaced with $B/\gcd(a,B)$ distinct values, each occurring equally often. The sum of these upper bounds over all tests is below one. Choose a grid point avoiding every boundary. Use its predicted high carries in the ordinary rows for $R_{d,i}$. The [base residue](spacing-construction.md) can now be computed.

## 2. Checking the outer digits

Solve the offset equations for a base in the selected class. The [intercept estimate](cadence-limit.md) gives $|z_{j,i}-b y_{j,i}|\le6(2^j-1)$. For $1\le j\le d$ the distance of $z_{j,i}$ from either endpoint of $[0,b]$ is at least

```math
\Delta=\frac b{2D}-6\cdot 2^d>8\cdot2^p.
```

Immediately after growth $i$, put the following pair at depth $0\le j<d$, high digit first. Here $z_{0,i}=0$ and $f_{-1,i}=0$.

```math
\big(z_{j,i}+f_{j,i},\quad z_{j+1,i}+f_{j-1,i}\big).
```

These are legal digits and the leading digit is one. In each ordinary row the two outputs from sum $w$ have the same subtracted term $br$, where $r$ is the high outgoing bit copied by the low outgoing carry. They differ only by their incoming bits. At the end of group $i$ the offset equation makes the output sum exactly $z_{j+1,i+1}+b f_{j,i+1}$. This is at least $\Delta$ from both ends of $[0,2b]$.

Work backwards through those ordinary rows. If their output sum has margin $m$ in $[0,2b]$, each output lies between $m/2-1$ and $b-m/2+1$. The input sum is $br$ plus half the output sum minus half the sum of the incoming bits. Its margin is at least $m/2-1$. This leaves positive digit margins through all $s_i$ rows. The next growth subtracts $b f_{j,i+1}$ from both outputs at the input slots. Its low digit has incoming bit $f_{j-1,i+1}$ and the high digit moves one place inward. The displayed pair is recovered for the next group. At depth $d$ that extra high digit becomes the first middle digit, $z_{d,i+1}+f_{d,i+1}$, using the carry from the middle.

## 3. The integer middle follows the prediction

Start the actual input after growth zero using the displayed ends and the single digit $\lfloor b\xi\rfloor$. After $t$ additions the difference of each middle digit from $b$ times the predicted real digit is bounded by

```math
E_t=2^t(6\cdot 2^d+2)-1.
```

The initial rounding error is less than one. A sum and one incoming bit introduce error at most $2E_t+1=E_{t+1}<b\delta$ for $t<p$. Thus every predicted carry is correct. Subtracting the same multiple of $b$ preserves the error bound. A new high digit satisfies it by the offset estimate. This joint induction verifies both ends and the middle through the full turn.

The [verifier](../scripts/primitive_spacing.py) uses a power-of-two grid and checks the entire integer sum as well as the carry fronts. For $p\le16$ it finds 947 qualifying ordered lists and tests all at $d=1,2,3,4,8$. The [results](../results/primitive_spacing.json) include three longer tests through 256 layers. The construction and its estimates here are paper proofs with executable checks. The [kernel report](../results/primitive_spacing_lean.json) concerns the lower bound.

```sh
python3 -B -I scripts/primitive_spacing.py
python3 -B -I scripts/primitive_spacing.py --lean
```
