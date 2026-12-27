# Adjacent bases with the same carry counts

**English** · [简体中文](rim-neighbors.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** For each $k\ge6$, take the two bases $2^k-2$ and $2^k-1$. In each there is a $4k$-digit integer whose first and last $2k-1$ digits reappear after two additions. The length grows only on the second step. **All carry bits used by the [prefix decoder](rim-prefix.md) agree** between the two calculations. Thus a bound of $2k+2$ layers has the optimal leading coefficient. This construction makes no infinite avoidance claim.

For $k=7$ the two words are below, with each digit written as a decimal label. The high ordinary carry bits begin `0101011110100` in both bases.

```text
126   1 123 5 114 23 78 93 64 122 8 108 35 56 0 124 13 55 35 108 7 122 64 94 78 23 114 5 123
127   1 124 5 115 23 79 93 66 120 14 97 59 9 1 126 107 8 59 97 13 120 66 94 79 23 115 5 124
```

## 1. Common carry bits

Write $B=2^k$, $d=2k-1$ and $M=2b+7=2B+a$ with $a=3,5$. Use the [outer-shell modulus](outer-base-arithmetic.md). Take $L_i$ to be the least positive residue of $3(-2)^i$ modulo $M$. Write $r_i=1$ when $2L_i>M$ and zero otherwise. Then

```math
L_{i+1}=(1+r_i)M-2L_i.
```

The positive residues $A_i$ of $3\cdot2^i$ have a simple form. For even $i$ take $L_i=A_i$ and for odd $i$ take $L_i=M-A_i$.

```math
A_i=\begin{cases}
3\cdot2^i & i<k,\\
B-a & i=k,\\
M-3a\cdot2^{i-k-1} & k<i<d,\\
2M-3a\cdot2^{k-2} & i=d.
\end{cases}
```

For $i<d$ we have $A_i>M/2$ exactly when $i=k-1$ or $k<i<2k-2$, independently of $a$. Hence both bases have identical $r_0,\dots,r_{d-1}$. Also $9\le L_i\le M-9$ for $2\le i\le d$. The [integer inequalities](../formal/RimNeighbors.lean) use $B\ge64$. The bit $r_d$ can differ. It is not read until the next layer.

## 2. Realizing the records with integers

Use [one group](rim-radix.md) with $c_0=e_0=z_0=0$, $f_i=1-r_i$, $c_{i+1}=r_i$, $e_{i+1}=f_i$. For $1\le i\le d$ put

```math
z_i=(L_i-5-2r_i+c_i)/2.
```

The recurrence for $L_i$ makes this an integer. We have $z_1=b-3$ and $1\le z_i\le b-3$ throughout. Set $q_0=b-2$. For $1\le i<d$ use

```math
q_i=b(1+r_i)-2+r_i-z_i-r_{i+1}.
```

At depth $i<d$ choose the high and low input digits $z_i+f_i$ and $q_i-z_i-f_i$. Substitution gives the ordinary outputs with sum $z_{i+1}+bf_i$, then the same high and low digits after the overflow. The [local proof](../formal/RimTwin.lean) checks the digit intervals and constructs both carry paths with identical updates.

Fill the two remaining input digits from high to low with $(0,b-2)$ if $r_d=0$ or $(1,b-1)$ if $r_d=1$. The first choice sends no high carry through the center, then the output pair has sum at least $2b-4$ and sends one on the next step. The second sends one, then the output pair has sum at most two and sends none. These are exactly the required $r_d,f_d$. The ends at the three times are $(1,b-3),(b-1,b-2),(1,b-3)$. The [program](../scripts/rim_radix.py) adds the actual words for [127 exponents](../results/rim_radix.json), including 1024.
