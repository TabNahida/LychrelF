# Depth-one Lychrel targets in 210 bases

**English** · [简体中文](alternating-roots.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In [210 bases](../results/alternating_roots.json) we can count two things at once. There are exponentially many strict Lychrel numbers of each sufficiently large width with **no predecessor**. Even after merging all starts with the same first image, the number of distinct images still grows at least exponentially.

Write $T$ for reverse-and-add and count palindromes from time zero. In this article a **root** has no positive predecessor. Every target counted here has depth one. Its entire set of positive-time ancestors consists of strict roots of the prescribed input width $D$. Its own width is $D+1$. Later mergers between targets are allowed.

## 1. An exact count in base 26

The first line reaches the second in one addition. Read `A` through `Z` as digits 0 through 25. The second line has exactly **689,089,166,900,816,281,600,000** positive-time ancestors. The first line is just one of them.

```text
ZCULEPTNDSHZZZAZAZZZQTGGZZGUVGANAAAAZAZAMAZAZAAAMTQFKUCY
BXFOVKGMZDSIZAYBLBZAYQTGHMZNQPNAMGGTRZAYBLBZAYHSEANFJWOFX
```

For every $D\ge56$ there is a target with **exactly** the following number of ancestors. Count the target once more if time zero is included.

```math
\begin{aligned}
N(56+2k)&=689089166900816281600000\cdot26^k,\\
N(57+2k)&=964724833661142794240000\cdot26^k.
\end{aligned}
```

For the odd width replace the four central digits `GUVG` of the first line by `NDHDM`. In either case surround the central word by $k$ copies of `Z` on the left and $k$ copies of `A` on the right. After seven or nine steps respectively these inputs reach a four-step family. Each new pair has sum 25 and has 26 ordered splits. The [Lean proof](../formal/Alternating26.lean) applies a [general depth-one criterion](../formal/BlockedFiber.lean) and proves the exact count at **every** width, including exhaustiveness and absence of any earlier generation. [Both kernels](../results/alternating_roots_lean.json) replay it.

## 2. Many targets at each width

The table gives simultaneous lower bounds on the number $I$ of distinct targets and the number $R$ of roots in their full preimages. The second row of each repeated base gives an additional collection. Trajectories from different collections in that base never meet, even at different times.

| $b$ | $D$ | $I$ | $R$ |
|---:|---:|---:|---:|
| 26 | 1,000 | $\ge5.73\times10^{264}$ | $\ge9.15\times10^{804}$ |
| 114 | 1,000 | $\ge1.04\times10^{193}$ | $\ge1.92\times10^{1046}$ |
| 114 | 1,000 | $\ge2.80\times10^{192}$ | $\ge1.04\times10^{1048}$ |
| 5954 | 7,000 | $\ge1.10\times10^{226}$ | $\ge3.43\times10^{11948}$ |
| 5954 | 7,000 | $\ge1.10\times10^{226}$ | $\ge3.14\times10^{11973}$ |

Take the reference widths $D_0,D_0+1$ from the [list](../results/alternating_roots.json). Choose $d$ of the same parity as $D$. At every $D=d+36+2k$ with $k\ge0$, put $n=b-1$. Let $P$ be the product of $b-|q-n|$ over the opposite sums $q$ of the chosen reference and of the 18 additional pairs in Section 4. A central digit makes no contribution. Then

```math
I\ge\mu^{\max(0,k-7)},\qquad
R\ge P b^k\lambda^{\max(0,k-6)}.
```

| Base class | Bases in the list | $\mu$ | $\lambda$ |
|---|---:|---:|---:|
| $b=26+8h$ | 150 | 3.71 | 1.75 |
| $b=30+8h$ | 60 | 3.85 | 1.87 |

The inequalities for the inserted pairs work for every integer $h\ge0$. To apply them one still needs an actual reference with the stated cut conditions. The list verifies 210 instances. The quantitative bounds use mathematical arguments and machine-checked integer certificates. The Lean result here covers Section 1.

## 3. Pasting seven steps into a reference

In a reference, reserve $w$ digits at each end and call the remaining middle $U$ of length $m$. All reversals of pieces keep their specified width. Write $X,Y$ for the high and low ends, use primes for the next step, and set $s=b^g$ where $g$ is the growth bit. Check a carry $c$ by the two exterior identities

```math
X+\mathrm{rev}(Y)+1-sc=sX',\qquad
Y+\mathrm{rev}(X)=Y'+b^wc.
```

The middle therefore maps to $U+\mathrm{rev}(U)+ab^m+c$ with $a=sc-1$. This means that inserting any number of pairs of sum $n$ at this cut preserves both ends. Each inserted pair becomes $(nc,n(1-c))$ in high-low order. The reference returns after four or eight steps with one or two such pairs added. Thus one pass of the check suffices for all further insertions.

We start before an overflow. The seven growth bits are `1010101`. First take $c=g$. At any cut of an inserted region allow $-1\le a<s$ and $c=0,1$. One edge of our graph moves one pair inward in all seven steps. At each step, if the input sum is $q$ and the inner cut is $(A,C)$, the two output digits satisfy

```math
s y=q+ba-A,\qquad x=q+c-bC,\qquad q'=x+y.
```

Pass $q'$ to the next step and require the seventh output sum to be $n$. A walk must start and end at the seven original cuts. The equations telescope, leaving the old middle and ends unchanged in their original widths. In the last step, $s=b,a=n,c=1$. Since $q'=n$, we have $A=q+bx\le n$, so $x=0$, $q=n$ and $(A,C)=(n,1)$. This repeats inward. At time seven we have rejoined the exact padded trajectory.

For the other orientation, complement the inserted digits and use $(s-2-a,1-c)$ in place of $(a,c)$. This preserves every identity and split count. The initial opposite sum at the outermost pair is $2b-3$, an odd number with only the splits $(n,n-1)$ and $(n-1,n)$. Both leading digits are nonzero. Later endpoints are $(1,b-3)$ and $(n,n-1)$ alternately. No palindrome occurs.

The [reference check](../scripts/alternating_roots.py) uses phases 1 and 3 of each return. For the eight-step bases [114, 126, 242, 834](short-cycles.md) and [1794, 3702](center-powers.md), phases 5 and 7 give a second family with reference widths increased by two. At the same input width it has one fewer inserted pair. Thus the two orbits enter opposite parities of the family parameter and remain disjoint. In [base 5954](deep-centers.md), take the two shorter starts and their second iterates. The two reference width pairs are both 6,155 and 6,156. Their extra entrance steps preserve the same cuts and they reach consecutive parameter values.

## 4. Why there is no second generation

The first image starts with 1 and ends with $b-3>1$. A step without overflow would have its leading digit at least as large as its last. Thus its input width is forced. At a fixed width the image [determines the opposite sums](quinary-fibers.md), including the center. A predecessor of any input would have to produce a leading digit greater than 1, so that earlier step could not overflow.

Prepend a particular 18-edge closed walk to every free walk. For example, in base 26 its input sums, from the outside in, are

```text
3 18 7 50 25 50 0 37 0 50 25 50 16 19 6 6 38 25
```

To read one of these sums $t$ as the output of a step without overflow, start with **all four** cuts $a=-1,0$ and $c=0,1$. For each $C=0,1$ solve

```math
2q=t-c+bC-ba+A,\qquad A\in\lbrace-1,0\rbrace.
```

Parity fixes $A$. Require $0\le q\le2n$ and both digits to be valid. The set of possible cuts becomes empty before leaving the block. The [two lists](../results/alternating_roots.json) give each $t$ as a constant plus a multiple of $h$. Check each parity of $h$ separately. All digit bounds then have affine slack. An initially negative slack with nonpositive slope rules out a transition throughout the progression. Even keeping every other transition gives the empty set. Complementing a block merely permutes the four cuts.

## 5. Checking both growth rates with integers

Every closed walk gives a list of initial sums. Fix a split of these sums. Ordinary addition fixes all the resulting digits. The equations in Section 3 then recover the next cut uniquely at every layer. The checker requires outgoing edges to have distinct vectors of low carries, so even vertices whose affine labels coincide at a particular base cannot cause double counting. Distinct walks give distinct lists and therefore distinct first images.

The two graphs have 6,992 and 7,319 vertices, with 21,528 and 23,352 edges. They are sufficient subgraphs. The [C++ search](../scripts/alternating_roots.cpp) goes backwards through seven additions. [Python](../scripts/alternating_roots.py) checks every edge forwards as an identity in $h$, including the digit bounds. At an overflow it checks that $q-A$ is a constant multiple of $b$ so that $y$ stays affine.

For targets use unit edge weights. For roots write $b=B+8h$ and $q=t+rh$. The number of splits divided by $b$ is bounded below by

```math
\frac{b-|q-(b-1)|}{b}\ge
\min\left(\frac{B-|t-(B-1)|}{B},\frac{8-|r-8|}{8}\right).
```

This follows by the triangle inequality. Scale the weights by a common denominator $L$ and call the resulting integer matrix $M$. Let $e$ be the unit vector at the neutral vertex. For the chosen rate $z$ and offset $a$ from Section 2 the verifier counts returns through length 127 and checks a nonnegative integer vector $v$ satisfying

```math
v\le M^{128}e,\qquad Mv\ge Lzv,\qquad v_0\ge L^{128}z^{128-a}.
```

Multiplication by $M$ preserves these inequalities and gives the required bound for every larger length. For the root count restore $b^k$ and the common product $P$. No rounding of a numerical eigenvalue enters the proof.

```sh
xmake -b alternating_roots
python3 scripts/alternating_roots.py --at 26 1000
python3 scripts/alternating_roots.py --at 5954 7000 --lean
```
