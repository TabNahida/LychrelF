# When one output alternates

**English** · [简体中文](strip-two.zh-CN.md) · [Topic index](topics.md)

Take [the strip problem](strip-limits.md) with $u=2$ and $v\ge3$ odd. Let $X$ alternate between two distinct digits and let $Y$ have least period $v$. At $v=3$ the maximum is nine in base three, seven in base four and five in all larger bases.

## 1. Bases $b\ge4$

Use the same carry bits as in [the parity proof](strip-parity.md). Set $z_i=c_i-c_{i+v}$, $f_i=d_i-d_{i+v}$ and $k=X_0-X_1$. The high digits repeat, the low digits switch. Subtraction gives

```math
(-1)^i k=z_i-f_{i+1}+b(f_i-z_{i+1}).
```

The two components of each state lie between $-1$ and $1$. Since $0<|k|<b$, the coefficient of $b$ is $-1,0$ or $1$. For five consecutive columns the three choices at each column leave no consistent state path. This small integer calculation is [FareyTwo.five](../formal/FareyTwo.lean), which treats the base symbolically. Hence $m\le v+4$.

At $v=3$ there is an extra constraint. The sum $z_0+z_3=c_0-c_6$ still has magnitude at most one, and so does $f_0+f_3$. For $b\ge5$ these bounds already preclude three consecutive columns, giving $m\le5$.

[FareyWide](../formal/FareyWide.lean) proves attainment by the following words, read from the outside in. Put $n=b-1$. Exponents indicate repetitions, and the last column gives the initial boundary carries.

| $v$ | $b$ | $X$ | $Y$ | $(c_0,d_0)$ |
| --- | --- | --- | --- | --- |
| $\ge5$ | $\ge4$ | $01$ | $0011\,n(10)^{(v-5)/2}$ | $(0,1)$ |
| $3$ | $4$ | $20$ | $311$ | $(0,0)$ |
| $3$ | $\ge5$ | $01$ | $11\,n$ | $(0,0)$ |

## 2. Where the modulus eight comes from

For $b=3$ consider $2v+r$ pairs with $0\le r\le v$. Run two full copies of $Y$ simultaneously. Their low patterns have opposite phases since $v$ is odd. For the first $r$ positions also run a third copy, with the original low phase. At each position choose one high digit shared by all active copies. A column has at most one successor for its four possible carry states once the two digits and current state are fixed.

Start the three copies in states $p,q,h$. After $v$ positions require the first two to end at $q,h$, respectively. This joins them into a single path. Once the third copy stops, only $4^2=16$ joint states remain. The choice of the alternating phase is known at every position.

For each ordered pair of distinct low digits the Boolean reachability relation on these states after 12 steps is identical to the one after 4 steps. The phases also coincide. Thus eight steps can be removed whenever there are at least twelve steps after the short copy. [FareyEight](../formal/FareyEight.lean) checks all endpoints by reduction in the kernel and proves the reduction for arbitrary lengths.

Write $e(v)=1$ for $v\equiv1\pmod8$ and $e(v)=3$ otherwise. For $v=3,5,7,9,11,13,15$ one finds a path with $r=e(v)$ and none with $r=e(v)+1$. At $v=3$ the latter check uses ten columns directly. For $v\ge17$ both tests reduce to $v-8$.

These checks allow $Y$ to have a smaller period. A constant word fails by the fourth column. Any other proper least period $a$ is an odd divisor of $v$ and the corresponding bound $2a+3$ is too small. Therefore the successful word really has least period $v$. [FareyJoin](../formal/FareyJoin.lean) and [FareyExact](../formal/FareyExact.lean) carry this argument back to ordinary carry paths.

For instance, $v=7$ reaches 17 pairs with `01` facing `0112002`. Moving to $v=9$ gives only 19 pairs with `10` facing `112002001`. Both start at $(0,0)$. The [examples](../results/strip_limits.json) include complete input and output integers.
