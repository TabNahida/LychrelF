# Counts of ancestors and of clear incoming paths

**English** · [简体中文](ancestor-counts.zh-CN.md) · [Topic index](topics.md)

For the ordinary reverse-and-add map $T_b$, let $M_b$ count the
positive integers that ever reach $`A_b=[1,0,b-1,b-2,b-1,0,0]_b`$,
including $A_b$ itself. Write $C_b$ for the number with no palindrome
from step 1 through arrival inclusive, and $D_b$ for the number
that also start nonpalindromic. Continue trajectories even after a
palindrome when computing membership. See [the definitions](positive-steps.md)
and [the times](entrance-times.md).

The three counts use **integers**, including all possible splittings
of a given pair of digit sums. A class with no positive hit contributes
its mass to $C_b$. It contributes the same mass to $D_b$ except for
one input if every two-digit sum is even. In that case splitting
each pair equally gives the unique palindromic input. For odd widths
the center is fixed and imposes no extra condition.

If $A_b$ avoids palindromes forever, $`C_b,D_b`$ count precisely the
Lychrel integers inside this particular inverse orbit under the
positive-time and strict conventions. Otherwise both Lychrel counts
there are zero. For example $C_{10}=921$ and $D_{10}=920$ but every
one of the 921 reaches a palindrome by step 13.

## Closed forms around a power of two

Fix $k\ge2$ and write $U=2^k$. Let $J_b$ be the number of
five-digit classes and $V_b$ their total mass.

| Base | $J_b$ | $V_b$ | $M_b$ | $C_b$ | $D_b$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 7 | 23 | 53 | 45 | 43 |
| 5 | 15 | 134 | 281 | 182 | 177 |
| 7 | 14 | 241 | 672 | 623 | 619 |
| 9 | 31 | 812 | 1,837 | 1,206 | 1,196 |
| 15 | 21 | 1,623 | 6,421 | 6,152 | 6,147 |
| 17 | 55 | 4,552 | 12,045 | 7,748 | 7,738 |
| 31 | 28 | 9,149 | 54,642 | 53,305 | 53,299 |
| 33 | 87 | 23,248 | 80,333 | 55,488 | 55,478 |

For $b=U-1$ the formulas are
```math
\begin{aligned}
 J_b &= 7(k-1),\\
 16V_b &= (39k-47)U^2+(12-36k)U+32k+48,\\
 48M_b &= 80U^3+(93k-477)U^2+(604-36k)U+48k-144,\\
 12D_b &= 20U^3+(21k-125)U^2+148U-28,\\
 C_b &= D_b+k+1-\mathbf1_{k=2}.
\end{aligned}
```
For $b=U+1$ the formulas are
```math
\begin{aligned}
 J_b &= 4k(k-1)+7,\\
 18V_b &= (96k-98)U^2+(360k-981)U-288k+2528,\\
 288M_b &= 477U^3+(1536k-788)U^2+(5760k-15264)U-4608k+38048,\\
 64C_b &= 97U^3+344U^2+624U+512-3072\mathbf1_{k=2},\\
 D_b &= C_b-10+5\mathbf1_{k=2}.
\end{aligned}
```
Although the number of classes has a different order on the two
sides, both five-digit masses have order $b^2\log b$.

### Derivation for the lower neighbor

Use the [five-digit roots](five-chains.md) and denote the three
A roots in table order by $P,Q,W$, with centers $d,2d,2d$.
For $s=2^j$, $`1\le j<k`$, the six-digit first sum is $X=s-1$.
Write $a=2b^2-1$ and $t=(b+X)/2$. The three codes satisfy
```math
F_Q=(a-b)(b+X),\qquad F_P=F_Q-d,\qquad
F_W=a(b+X)-b(X+1).
```
The basic root $(b-1,b-1,b-1)$ has one halving.
$P$ has none, $W$ has one. Indeed $d$ is odd,
$F_W=(b-1)((2b+1)(b+X)+b)$, and $b+X$ is even.
If $s\ge4$, $t$ is odd, so $Q$ has two halvings.
For $s=2$ the first sum of $Q$ is $b$, limiting it to
$k-1$ halvings. This gives $2+6(k-2)+(k+3)$ classes.

For the masses, use $H(x)L(y)$ from the [splitting rule](six-ancestors.md#counting-integers).
The basic pair contributes $b(b-1)+d(d+1)$. Each $s$ contributes

| Class or classes | Mass |
| --- | ---: |
| $P,Q,W$ at the root | $2(U-s)^2+(U-s)s$ |
| First halves of $Q,W$ | $(t-1)(t+s/2)$ |
| Second half of $Q$ if $s\ge4$ | $(t-1)(2b+1-t)/4$ |

For example the first halves have triples
$(t-1,2b-1-t,b-1)$ and $(t-1,2b-1-s/2,b-1)$.
For $s=2$ the $h$-th half of $Q$ has triple
$(v-1,2b-1-v,b-1)$ with $v=U/2^h$. Its remaining mass,
for $2\le h\le k-1$, is
$\sum_{j=1}^{k-2}2^j(2^j-1)=U^2/12-U/2+2/3$.

To obtain $C_b$ omit the half of the basic root and the second
halves in the last line of the table. These and only these classes
produce a palindrome on the incoming path. For a five-to-five
step the two output digit differences in [the doubling proof](five-chains.md#why-doubling-works)
are the carry bits $j,l$. Both vanish exactly when the output
outer and second sums are even. A growth step to R or A cannot
be palindromic here since the six-digit first sum is odd.
For strict clearance additionally remove the palindromic
splitting of the basic root and those of the first halves of $Q$
for $s\ge4$, a total of $k-1$.

The six-digit contribution to each count is
$`R+\sum_{j=1}^{k-1}Q_6(2^j-1)`$, where $R=b(b-1)^2$ and
$Q_6$ is the polynomial $Q$ in the six-digit mass table.
All its first sums are odd. Finally add the target and the
[short contributions](entrance-times.md) of
$(b^2+4b-1)/2$, $3d+2-\mathbf1_{k=2}$ and $3d$ respectively.
Summing the geometric series gives the first set of formulas.

### Derivation for the upper neighbor

Now $d=U/2$. The basic root has $k$ halvings, and $P,Q,W$
at $X=d$ have $k-1,k,k$ respectively. The first $k-1$ divisions
of each are componentwise. At the last division $Q,W$ give
$(1,b,d+1)$ and $(1,b+1,d+1)$. For $X=2^j$, $0\le j\le k-2$,
each of the four D roots has $j$ halvings. The E roots occur
only for $j\ge1$ and have $j-1$ halvings. All of these divisions
are componentwise. To check the end, the code of a D root is
$(2b^2+b)X$ plus a multiple of $d$. For E the center contributes
$3X/2$ and the rest is a multiple of $X$. Thus the exact valuations
are $j,j-1$ respectively. The total number of classes is
$k+1+3k+2+4(k-1)^2$.

The basic mass is $\sum_{j=0}^k 2^j(2^j+1)$.
The three A chains contribute
```math
3(d+1)^2+\sum_{j=0}^{k-2}(15\cdot4^j+9\cdot2^j)+2b-3.
```
For a group of four D roots use $c=2$ and $m=j$.
For a group of four E roots use $c=4$ and $m=j-1$.
Their total including all halvings is
```math
2(b-X)(b+1)
+4(U+X)(1-2^{-m})
+\frac23(U+X)(U+cX)(1-4^{-m}).
```
Indeed, on division by $2^h$, $1\le h\le m$, the outer count
is $(U+X)/2^h$. The two inner counts sum to
$2+(U+cX)/2^h$, each occurring for two centers.
Summing these expressions over $j$ gives $V_b$ above.

All nontrivial halves of the basic and A roots reach a palindrome
in one or two steps. So do the halves of D and E, as their first
step is a componentwise doubling. D and all E rows after the
first also fail the six-digit test. This leaves the basic and
three A roots, and, for $k\ge3$, the four roots leading to
the first E row. They grow to nonpalindromes. Their first and last
digits differ except possibly when $X=2$. For A at $b=5$ the
four digits between the endpoints are $1243,1333,2242$.
For E at $b=9$ they are $1465,1555,2374,2464$. Each list
excludes an internal palindrome. Thus the positive clear contribution from width
five is
```math
b(b-1)+3(d+1)^2+2(b-d/2)(b+1)\mathbf1_{k\ge3}.
```
For strict clearance subtract four for the first four roots and
four more if the E roots occur.

At width six sum the [mass table](six-ancestors.md#counting-integers)
for the full count. For positive clearance keep just
$R+Q_6(d)+(d/2)(3d/2+1)^2$. Strict clearance loses one from A
and another from E at $k\ge3$. There are no short ancestors, so
add just one more for $A_b$. Expansion uses
$\sum_{j=l}^h 2^{rj}=(2^{r(h+1)}-2^{rl})/(2^r-1)$ for nonzero
$r$ and $h-l+1$ for $r=0$ on nonempty ranges. This yields
the second set of formulas.

## Exactly how much does counting the input change?

Let $`G_b=C_b-D_b`$. This counts the palindromic seeds that pass
every **positive** test through arrival, even if another palindrome
appears later. The following formula applies to all bases.

* For $b$ even, $G_b=0$ when $b$ is a power of two and 1 otherwise.
* For $b\equiv1\bmod4$, $G_b=5$ if $b\equiv5\bmod8$ and 10 otherwise.
* For $b\equiv3\bmod4$ write $b+1=2^k t$ with $t$ odd. Then

```math
G_b=\begin{cases}
k+1-\mathbf1_{k=2},&t=1,\\
k+4-\mathbf1_{b+2t-1\ \text{is a power of two}},&t>1.
\end{cases}
```

In fact the positive count itself needs only the six-digit
A parameters, without enumerating any halving chains. For even
$b$ use the [full even count](even-entrance.md) since every path
is clear. For $b=2d+1$ odd start at
```math
1+b(b-1)^2+b(b-1).
```
If $b=2^k-1$ add the short count $3d+2-\mathbf1_{b=3}$.
If $d$ is even, put $x=d/2$ and add
```math
x(3x+1)^2+2(b-x)(b+1)\mathbf1_{x\ \text{even}}.
```
Finally for each positive integer $X=(d+1)/2^i-1$ with $i\ge0$
add
```math
Q_6(X)+(b-X)(2b-X+1).
```
When $X$ is odd, write $v=b+X$ and $q$ for its odd part and
also add
```math
(v/2-1)(X+1)/2+(v^2-q^2)/3-v+q.
```
The resulting integer is $C_b$. Thus subtracting $G_b$ gives
$D_b$ in the same number of terms.

**Derivation.** The six-digit criterion keeps R, A, B and the
first E. In width five the basic root and all three A roots
grow to nonpalindromes. Since the outer output digits are
$1,X-1$ for a nonbasic root, the only special case is $X=2$.
For the three A roots the four intervening digits are
$`[1,b-3,b-1,b-2]`$, $`[1,b-2,b-2,b-2]`$ and
$`[2,b-3,b-1,b-3]`$. None is palindromic for $b\ge5$.
The first E has roots only when $x=d/2$ is even. They also
grow to nonpalindromes, including the four outputs at $b=9$
checked above. D and any later E already have a positive hit
in their continuation at width six.

The basic and first E roots, and A roots with even $X$, have
both sums even. Any five-digit predecessor of one must give
an immediate palindrome by the carry formula. This proves the
stated contributions from these groups and gives the entire
answer for even $d$. For $G_b$ in that case the basic and three
A roots and the six-digit A row contribute five. The four E
roots and the first six-digit E contribute five more exactly
when $d/2$ is even.

It remains to treat odd $X$ and hence odd $d$. Use $P,Q,W$
as in the lower-neighbor proof. The code of $P$ is odd. The
only half of $W$ is $(v/2-1,2b-1-(X+1)/2,b-1)$. Its first
two coordinates have opposite parity since their difference
is odd for $b\equiv3\bmod4$. This gives its term in $C_b$ and
nothing in $G_b$. The $h$-th half of $Q$ up to $h=\nu_2(v)$
has the form
```math
(s-1,2b-1-s,b-1),\qquad s=v/2^h.
```
Omit $s=1$, whose mass is zero. All these halves have clear
paths, since each output on the way back up has odd first sum.
The sum of $s(s-1)$ over $1\le h\le\nu_2(v)$ is
$(v^2-q^2)/3-v+q$. Only $`s=q>1`$ admits an initial palindrome.
Any still earlier half would therefore hit a palindrome at a
positive time.

When $`t>1`$, the last A parameter $t-1$ is even. Its three roots
and the six-digit A row contribute four to $G_b$. There is also
one basic root. Among the $k-1$ odd parameters each gives one
palindromic splitting in its Q chain unless $b+X$ is a power
of two. For $X\equiv3\bmod4$, $b+X$ is 2 modulo 4 and exceeds
two. Only $X=2t-1$ can be exceptional. This proves the formula.
The case $t=1$ was counted in the lower-neighbor proof.

### Aggregating the convention change

For every $N\ge3$ the count over all bases through $2^N$ is
```math
\boxed{\displaystyle
\sum_{b=2}^{2^N}G_b
=33\cdot2^{N-3}-4N-9-
      \sum_{\substack{3\le j<N\\ j\ \mathrm{odd}}}
      \left\lfloor\frac{N-1}{j}\right\rfloor .}
```
Even bases contribute $2^{N-1}-N$, and the $1\bmod4$ bases
contribute $15\cdot2^{N-3}-10$. Among $3\bmod4$ bases each
$`2\le k<N`$ occurs $2^{N-k-1}$ times and $k=N$ occurs once.
Summing $k+4$ and correcting the $t=1$ cases gives
$7\cdot2^{N-2}-3N+1$ before subtracting the remaining exceptions.

Write $a=k-1\ge1$. The exception for $`t>1`$ is equivalent to
$(2^a+1)t=2^m+1$. Dividing $m=aj+r$, $`0\le r<a`$, gives
$(-1)^j2^r\equiv-1\bmod(2^a+1)$. This forces $r=0$ and $j$
odd, and $`t>1`$ forces $j\ge3$. Conversely each such pair works,
since the quotient is odd. The base $b=2^{a+1}t-1$ lies strictly
between $2^m$ and $2^{m+1}$, so the pairs to subtract have
$`aj<N`$. This is the floor sum. In particular the mean change
per base along these intervals tends to $33/8$.

At $N=20$, the two independent C++ searches agree on **23,066,610**
classes below the target. Multiplying by the numbers of splittings
and including all 1,048,575 targets gives the following exact counts.

| Pairs of a base and a positive input | Count |
| --- | ---: |
| Members | 397,917,170,922,019,256,272,756 |
| Clear at positive times | 384,817,421,174,728,767,014,004 |
| Clear starting at time zero | 384,817,421,174,728,762,688,735 |
| Difference | 4,325,269 |

The [interval verifier](../scripts/verify_inverse_interval.py)
compares every class and both times, recomputes the multiplicities
and compares the formulas for $`C_b,G_b`$ in every base. The
[report](../results/inverse_interval.json) also lists first-hit
histograms weighted by inputs. Just one class gives the latest
first hit, at time 12, but that class represents 255 inputs.

~~~sh
python3 -B scripts/verify_inverse_interval.py --workers 4
~~~

## Uniform asymptotics in every base

Put $L=\lfloor\log_2 b\rfloor+1$. For odd $b$, set
$k=\nu_2(b+1)$ if $b\equiv3\bmod4$ and $k=\nu_2(b-1)$ otherwise.
Write $u=2^{-k}$. The leading coefficients are

| Base | $c_b$ for $M_b$ | $p_b$ for $C_b$ and $D_b$ |
| --- | ---: | ---: |
| Even | $1$ | $1$ |
| $3\bmod4$ | $5/3-u/4-7u^2/24$ | $5/3-u/2-u^2/6$ |
| $1\bmod4$ | $53/32+3u^2/4-15u^3/4$ | $97/64$ |

Each of the three errors after multiplication by $b^3$ is bounded
by $128b^2 L$. The two neighbor formulas show the logarithmic
factor in the error for $M_b$ cannot be removed in general.

**Proof.** Width six controls the leading term. In the
[six-digit table](six-ancestors.md), replace $d$ by $b/2$,
$x_i$ by $b/2^{i+1}$ and the last $y$ by $bu/2$. Drop additive
constants in the splitting factors. For $b\equiv3\bmod4$ the
root and the A,B pairs contribute
```math
1+\frac18\sum_{i=0}^{k-1}(4^{-i}+2\cdot2^{-i})
=5/3-u/2-u^2/6.
```
C adds $u(2-u)/8$ to the total only. In this leading-term
calculation include the last zero row if it occurs, even when
its scaled approximation is positive.

For $b\equiv1\bmod4$ the leading term for the total is
```math
1+\frac38+\frac{15}{64}+\frac{21}8\sum_{i=2}^{k-1}8^{-i}
      +\frac34u^2(1-u).
```
The first E row contributes $9/64$ and is the only clear
six-digit row beyond the root and the first A and B.
Each actual splitting factor and its leading approximation
is at most $b$. The changes in the factors are at most five,
by the table and $`|x_i-b/2^{i+1}|\le1`$, $`|y-bu/2|\le1`$.
Telescoping bounds the mass error by $15b^2$ per row.
There are at most $2L+2$ rows including terminal placeholders.
Allow one additional subtraction per row for an initially
palindromic splitting. Thus $60b^2 L$ covers the six-digit errors.

Each six-digit class has at most five growth roots of width five.
Each such root starts a single [chain of halves](five-chains.md).
At level $h\ge0$ the outer count is bounded by $2b/2^h$ and
the other count by $b$. The entire chain therefore contributes
at most $4b^2$. This gives at most $60b^2 L$ inputs of width
five. The target and shorter inputs contribute at most $2b^2$.
Adding proves the stated bound. The same argument gives
$O(L^2)$ classes in all, attained in order at $2^k+1$.

In particular
```math
\liminf_b M_b/b^3=1,\quad \limsup_b M_b/b^3=5/3,\qquad
\liminf_b D_b/M_b=\liminf_b C_b/M_b=3104/3401.
```
The upper envelope for $M_b/b^3$ is approached along $2^k-1$.
For the clearance ratios the smallest limiting value occurs
when $\nu_2(b-1)=3$. Indeed on the $1\bmod4$ side the denominator
coefficient is largest at $u=1/8$ among the allowed dyadic values.
On the other odd side the lost coefficient is at most $7/128$,
and even bases have limiting ratio one.

### Averaging over bases

For either odd family the bases with exact valuation $k$ occupy
one residue class modulo $2^{k+1}$, of density $2^{-k-1}$.
The even bases occupy half the integers. Summing the coefficients
with those weights gives mean values $3539/2688$ and $6845/5376$
respectively. For example
$\sum_{k\ge2}2^{-k-1}u^r$ for $r=0,1,2,3$ is respectively
$1/4,1/24,1/112,1/480$. Counting each residue class incurs error
at most one. Subtract the limiting constant on each of the two
odd residue classes modulo four first. The remaining coefficients
are absolutely summable over $k$, so the cumulative error for
the leading coefficients is bounded. Partial summation then gives
```math
\begin{aligned}
 \sum_{2\le b\le B} M_b &= \frac{3539}{10752}B^4+O(B^3\log B),\\
 \sum_{2\le b\le B} C_b &= \frac{6845}{21504}B^4+O(B^3\log B),\\
 \sum_{2\le b\le B} D_b &= \frac{6845}{21504}B^4+O(B^3\log B).
\end{aligned}
```
Thus among all pairs of a base up to $B$ and a member of its
incoming set, the fraction with a clear incoming path tends to
$6845/7078$ under either convention. This is an average weighted by
the sizes of the incoming sets. It gives no probability of
infinite avoidance or of avoidance for an arbitrary integer.

## Scope and checks

The class descriptions behind these sums and the depth limit have
[formal proofs](formal-suite.md). The expansions, series and limits
on this page are mathematical derivations outside the kernel checks.
The [arithmetic verifier](../scripts/verify_five_chains.py) compares
the formulas with exact GMP counts, checks integrality before
division and checks the uniform errors with rational arithmetic.
The [tests](../tests/test_five_chains.py) include all neighbor
parameters from 2 through 32 for width five, as well as the two
exceptional bases at $k=2$. See the [report](../results/five_chains.json).
