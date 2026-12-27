# Which bases allow a four-digit interior in eight alternating steps?

**English** · [简体中文](quad-spectrum.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In a reverse-and-add search, checking the middle of the numeral can eliminate more than three quarters of the bases before any search for the two ends. Below is an exact test for one specific middle. **Base 10 passes** with four patterns, even though the required exterior is [impossible in base 10](decimal-ends.md).

## 1. A test by hand

Consider a [word return](word-returns.md) in which one nonconstant block of four digits is repeated in the middle and eight additions insert one more copy. Ordinary steps and steps growing by one digit alternate. Start just before an ordinary step at length divisible by four. This phase occurs once in the round. Count interior words with positions labelled from the low side, keeping rotations distinct when the words differ. Require cyclic carries, exact return of the interior and solvability of the two digit-sum congruences below. Leave the finite ends unspecified.

Put $n=b-1$. Exclude $b=2,6,46$ first. Let $u$ be the largest divisor of 255 for which $u^2\mid n$, and set $r=n/u^2$. Apply the indicated test to $r$.

| $u$ | Modulus | The interior exists exactly when the residue is |
|---:|---:|---|
| 1 | 65 | in 1, 5, 9, 11, 17, 24, 27, 36, 37, 45, 50, 55, 59, 63 |
| 3 | 65 | in 0, 1, 3, 4, 5, 7, 11, 13, 15, 20, 21, 26, 29, 33, 35, 36, 38, 39, 44, 46, 48, 52, 53, 59 |
| 5 | 13 | in 0, 1, 2, 7, 8, 10 |
| 17 | 65 | outside 1, 14, 19, 27, 28, 31, 36, 37, 42, 46, 51, 57, 58 |
| 51 | 65 | outside 31, 32, 33 |
| 15, 85, 255 | 1 | unrestricted |

For example, base 10 has $u=3$ and $r=1$. In order from least to most significant, its four words are `0198`, `0792`, `9207` and `9801`. The zero in the first position is allowed inside a numeral. Base 1446 has $u=17$ and $r=5$ and admits eight words.

The natural density is **205142/845325**, about 24.27%. For comparison the [three-digit, six-step test](triple-spectrum.md) gives $6/49$. Both positivity and multiplicity here have least eventual period **845325**. The mean number of words per base is $149212/93925$. The count is always divisible by four and attains 1,856 exactly when $845325\mid n$.

For positive exponents $k$ this gives three shorter tests. Each line is necessary and sufficient for that same interior.

```math
\begin{aligned}
b=2^k &:\quad k>1\ \land\ (6\mid k\ \lor\ k\equiv1\pmod{12}\ \lor\ 136\mid k),\\
b=3^k &:\quad 60\mid k\ \lor\ 272\mid k,\\
b=10^k &:\quad k\bmod 6\le3\ \lor\ k\equiv544\pmod{816}.
\end{aligned}
```

## 2. From a cyclic word to an arithmetic progression

Write $D$ for the digit sum of one copy and $E$ for the digit sum of all fixed parts. Modulo $n$, one addition doubles the value. Compare the return at two consecutive parameters, then substitute back.

```math
255D\equiv0\pmod n,\qquad 255E\equiv D\pmod n.
```

Only $\gcd(255,n)\mid D$ is needed to solve the second congruence. In step $t$, let $q_i$ be the sum of the digits at residues $i$ and $s-i$ modulo four, where $s$ is the high residue opposite zero. The initial vector is $(a,D-a,D-a,a)$. The eight values of $s$ before addition are $3,3,0,0,1,1,2,2$. Let $c_i$ be the outgoing carry of column $i$. With $s'$ the next axis, use

```math
y_i=q_i-nc_i+c_{i-1}-c_i,\qquad
0\le y_i\le n,\qquad q'_i=y_i+y_{s'-i}.
```

A constant $q$ forces the next periodic word to be constant, even at $q_i=n$ where a cyclic carry must be all zero or all one. Thus $2a\ne D$ is necessary, and every surviving cyclic carry is unique. The last $y$ supplies the actual initial digits. This also proves sufficiency for the local problem and prevents counting the same word twice.

If mirrored columns have unequal outgoing carries their common sum is $n$, and each copies its incoming bit. This leaves four masks at each odd axis and ten at each even axis, or $4^4 10^4=2560000$ branches. For a fixed branch put $C=\sum_{t=0}^7 2^{7-t}\sum_i c_{t,i}$. Each block sum becomes twice its old value minus $n$ times the carry count. Iterating the vector equations also gives $q_{8,0}=160D-64a-Sn+H$, where $-Sn+H$ is the output at zero initial vector with those carry bits held fixed. Hence

```math
255D=Cn,\qquad 65a=160D-Sn+H.
```

Reduce $C/255=j/d$. Since 255 is square-free, integrality of $D$ together with $\gcd(255,n)\mid D$ is equivalent to $n=d^2x$ for a positive integer $x$. Indeed $d\mid n$ and $d\mid D$ force a second copy of $d$ in $n$. Conversely all other common prime factors already divide $n/d$. Now $D=jdx$ and integrality of $a$ gives a linear congruence modulo 65. The digit bounds cut out an interval in $x$. Remove the flat case $2a=D$.

## 3. The finite verification

The [C++ enumeration](../scripts/quad_spectrum.cpp) propagates offsets forwards. Independently the [Python audit](../scripts/quad_spectrum.py) pulls two coordinate rows backwards, then solves the two equations in $a,D-a$ with absolute determinant 16,575. Both recover the same 5,148 carry words, coefficients and progressions. Each surviving domain is an infinite progression with no gaps.

The [149 rows with multiplicities](../results/quad_spectrum.json) use $n$, with each row giving first term, step and weight. The least common multiple of the steps is $P=3^2\cdot5^2\cdot13\cdot17^2$. Extending all rows backwards changes only $n=1,5,45$, from zero to four. The residue table has period dividing $P$ away from those exceptions. Compare it against the progressions in the first two periods. In the periodic part every shift by $P/p$ for a prime $p\mid P$ changes positivity somewhere. This proves minimality.

For the three power tests the residues modulo $P$ repeat from exponent six onwards after 2,040, 4,080 and 816 exponents respectively. These lengths are also periods of the proposed tests after exponent six. The audit checks the initial segment and one full period of each.

```sh
xmake -b quad_spectrum
python3 scripts/quad_spectrum.py --audit
```
