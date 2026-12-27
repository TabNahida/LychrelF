# Counting all two-round certificates in every power-of-two base

**English** · [简体中文](slow-graph.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** A single graph describes all solutions of the [affine test](slow-returns.md) at $h=1$ in every base $4,8,16,32,\ldots$. Binary has its own graph. Each counted start is a strict Lychrel number. At any given width no two of its counted trajectories ever meet, even at different times.

| Digits $D$ | Binary | Each larger power of two |
|---:|---:|---:|
| 7 | 1 | 1 |
| 14 | 4 | 2 |
| 30 | 420 | 122 |
| 50 | 112,995 | 16,536 |
| 100 | 133,926,300,411 | 3,389,049,545 |
| 200 | **188,170,859,894,563,508,164,884** | **142,792,925,317,411,823,944** |

Let $b=2^r$, $R=r+1$, $n=b-1$ and $T$ denote reverse-and-add. Count the $D$-digit solutions of $T^{2R}(x)=bx+(b^2-1)b^{D-1}$ for $D\ge4$. The least width is seven. The unique word there is $(1,0,n,n-1,n,0,0)$. In bases $b\ge4$ every digit of every solution lies in $\lbrace 0,1,b-2,b-1\rbrace$. Replacing the four digits of a base-four solution by these four in order gives a bijection at every width.

## 1. Read alternating pairs from two numbers

Write $U=x$, $V=T^R(U)$. By the certificate theorem, both have the form `10 C 00` and $T^R(V)=P_1(U)$, where $P_1$ inserts $n$ after the two leading digits and zero before the last two. Index the pairs from zero outside in. During one round the first $r$ additions keep the width. The last adds one digit and moves the high output of column $i$ to index $i+1$ while the low output stays at $i$.

A cut $(A,F,a,f)$ records carries. For the first $r$ additions, $A$ encodes the high carries leaving the pair and $F$ the low carries entering it. Use binary, earliest bit first. The last addition contributes bits $a,f$ in the same directions. The next cut $(C,D',c,d)$ has the high carries entering and low carries leaving the pair. The state is $(H,L,t,w)$ with high input $H$, low output $L$, active cut $t$ and waiting cut $w$.

Choose a low input digit $E$. If $S$ is the sum of the two digits just before the final addition and $Y$ is the high output digit, the columns satisfy

```math
S=L+bd-f,\qquad Y=S+c-ba,\qquad
S+b(A+D')=b(H+E)+C+F .
```

The last equation follows by unrolling the doublings. It fixes $C$ modulo $b$, so $C$ is unique. Check each ordinary addition by direct digit arithmetic, rejecting a wrong carry or digit. Move to $(Y,E,w,(C,D',c,d))$.

Start at $(n,0,t_0,t_0)$ with $t_0=(n,0,0,1)$. The first high digit past the two leading digits of $V$ is $n$. Indeed, just before the overflow the second pair sums to $n$, with no high carry entering it, since the new second digit must be zero. The low digit at position two of $P_1(U)$ is zero by insertion.

* Read pair $i$ of $V$ first, starting at $i=2$. The output is in $P_1(U)$. Its high digit $Y$ is high digit $i$ of $U$. Its low digit $L$ is low digit $i-1$ of $U$.
* Read pair $i$ of $U$ next. Its low output is the digit $E$ just chosen in $V$. Its high output is high digit $i+1$ of $V$. Repeat with the two updated cuts.

After $D-4$ edges the waiting row is finished and the active row has one central digit left. Write $t^\ast$ for the cut swapping high and low fields. Accept exactly if $w=w^\ast$ and an edge to $(L,H,w,t^\ast)$ is possible. The latter uses the same central digit on both sides and enforces its carries. These tests join the two half calculations with no missing column.

For reconstruction number the vertices on the path $0$ through $D-4$ in order of visit, including repeats. Write `10`, the high fields at odd positions in order, the low fields at positive even positions in reverse order, and `00`. All the carries are forced by the actual additions, so each word has just one path.

## 2. Which trajectories first appear at this width?

Prepending the loop at the initial vertex exchanges odd and even positions in the path. Reading it gives $V=T^R(U)$, including its extra $n$ on the high side. Conversely a path beginning with this loop loses it to produce a shorter solution. If $a_D$ is the number of solutions at width $D$, exactly $a_D-a_{D-1}$ of their trajectories have no shorter **passing** representative. Removing all initial loops identifies the first such representative on a trajectory. The [intersection theorem](slow-returns.md) rules out every other way to merge. A number outside this test may still precede it.

## 3. Exact counts

After trimming, the binary graph has 62 vertices, 74 edges and eight possible stops. In every larger power-of-two base the counts are 44, 50 and four. The [bit calculation](slow-bits.md) proves the uniform result for all $r\ge2$. For the generating function $A(z)=\sum_{D\ge4}a_D z^D$ put

```math
B(z)=1-z-z^7-z^9+z^{10}-z^{14}+z^{16}.
```

```math
A(z)=
\begin{cases}
\frac{z^7+z^9+z^{12}+2z^{15}-z^{16}}
 {B(z)-z^{11}-z^{14}-z^{17}} & b=2,\\
\frac{z^7+z^{15}-z^{16}}{B(z)} & b\ge4 .
\end{cases}
```

Multiply by the denominator and subtract the numerator. After all shifts have started and the numerator ends, the residuals are one linear functional of successive powers of the adjacency matrix. By Cayley–Hamilton, as many consecutive zeros as vertices suffice. [The verifier](../scripts/slow_returns.py) checks every coefficient through 82 and 63 respectively.

## 4. Reproduce the results

The [saved graphs](../results/slow_returns.json) include every digit field and edge. The [C++ search](../scripts/slow_returns.cpp) independently tests all 5,636,844,984 inputs with $1\le r\le6$ and $4\le D\le\lfloor30/r\rfloor$. It looks for the first hit through $h=\min(12,\lfloor(\lfloor62/r\rfloor-D)/2\rfloor)$. All 1,737 hits occur first at $h=1$. The exhaustive graph and the finite search are separate checks. The [kernel replay](../results/slow_returns_lean.json) proves the certificate and intersection rules. The graph counts use the column argument and finite computations.

```sh
python3 -B -I scripts/slow_returns.py
xmake -b slow_returns
python3 -B -I scripts/slow_returns.py --search --workers 4
```
