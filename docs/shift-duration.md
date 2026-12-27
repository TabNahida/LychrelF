# How long the doubling formula lasts

**English** · [简体中文](shift-duration.zh-CN.md) · [Topic index](topics.md)

Take a [one-step shift](one-shift.md), so the first sum is $bx$ in base $b\ge3$. Set $2^r\le b<2^{r+1}$. Write the start as $x=(b^2-1)C$ with the symmetric binary digit string for $C$ described there.

```math
T_b^{j+1}(x)=\bigl(1+(b-1)2^j\bigr)x .
```

The identity always holds for $0\le j\le r$. It holds **one step longer** if and only if both of the following conditions hold.

- The base is not a power of two.
- Every run of $C$, of zeros as well as ones, has length at least three.

Whenever the extra step holds, the very next step breaks the identity. The statement concerns the initial uninterrupted interval. It puts no restriction on a later isolated coincidence.

For instance, decimal 1089 reaches a palindrome on step four. Decimal 10989 follows the formula through step five, reaching $145\cdot10989=1593405$. The next term is 6637356, different from $289\cdot10989$.

## Recover the entire carry sequence

Let a symmetric row of coefficients $w_0,\ldots,w_D$ in low-to-high order represent an integer $Y$. Suppose the normalized digits $z_i$ have width $D+1$ with no overflow, and every carry is zero or one. Write

```math
w_i+k_i=z_i+b k_{i+1},\qquad k_0=k_{D+1}=0 .
```

Summing once forward and once backward gives a useful identity. Here $R_b$ is digit reversal.

```math
Y-R_b(Y)=(b^2-1)\sum_{i=0}^{D} k_{D-i} b^i .
```

The difference determines all carries because the quotient on the right has a unique fixed-width base expansion. In particular this works on the result of any reverse-and-add step with unchanged width. It also proves that such a step gives a palindrome exactly when no carry was used.

## Apply the test to the boundary

Use $t=2^r$ and write $Y=(1+(b-1)t)x$. A further step of the formula means $Y-R_b(Y)=x$. For $t<b$ the symmetric row from the [local calculation](one-shift.md) has end coefficients $t-1$, so normalization cannot overflow. We already know the carry sequence giving difference $x$ at the first sum $bx$. It is exactly the padded digit sequence $c_i$ of $C$. By uniqueness, it must be used again.

With these prescribed carries the digit $w_i+c_i-bc_{i+1}$ fails the digit bounds only on `0110` and `1001`. They give $b-2t<0$ and $2t-1\ge b$, respectively. Excluding both windows means every run has length at least three. For $t=b$ the required reversal $tR_b(x)$ ends in zero, impossible for the reversal of a positive integer.

Finally, suppose the identity were to continue from a parameter $b<s<2b$. Since $R_b(x)=(b-1)x$ and $x$ has $D$ digits,

```math
b^{D+1}\le b^2x\le x+sR_b(x)<2b^{D+1}.
```

The leading digit is 1. Its reversal would have to equal $sR_b(x)$, so its units digit requires $s\equiv1\pmod b$ and hence $s=b+1$. This is $b^2x$, whose reversal equals $R_b(x)$, contradicting the required value.

The [carry identity](../formal/CarryDifference.lean), [extra-step test](../formal/OneExtension.lean) and [exact stopping theorem](../formal/OneDuration.lean) are kernel-checked. When $b+1$ is a power of two, the extra step gives precisely a [second one-digit shift](mersenne-shifts.md).
