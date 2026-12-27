# One exact shift certifies a strict Lychrel number

**English** · [简体中文](shift-certificate.zh-CN.md) · [Topic index](topics.md)

Let $T_b$ add a positive integer to its ordinary digit reversal in base $b$. No padding is used. When $b=2^r$ and $r\ge1$, there is a finite certificate for infinitely many strict Lychrel numbers.

```math
x>0,\qquad T_b^{r+1}(x)=bx
\quad\Longrightarrow\quad
T_b^j(x)\ne R_b(T_b^j(x))\quad(j\ge0).
```

Here $R_b$ is reversal. For example, $(10110100)_2=180$ gives $180\to225\to360$ in decimal. Two additions suffice to certify its whole orbit. There is no assumption that the shift keeps working. The next two additions give $405$ and $744$, so the second shift already fails.

There are two useful versions without knowing the base is a power of two in advance. One shift from a multiple of $b^2$ suffices. So do two consecutive shifts with the same delay. See [rigidity of the delays](shift-rigidity.md) for the exact hypotheses and the exception for unequal delays.

## All solutions and their exact durations

Use the [moving-cut notation](power-cuts.md). In an even number of chunks of widths $a_i$, alternate $`10\,(b-1)^{a_i-2}`$ with its digitwise complement. Here the power on a digit means repetition. Write $H_i$ and $J_i$ for the total widths of the first and last $i$ chunks. For **every** $k\ge1$ the following are equivalent.

1. $T_b^{j(r+1)}(x)=b^j x$ for every $1\le j\le k$.
2. The digits of $x$ are a valid moving-cut word and all internal heights $h_i=1+H_i-J_i$ are at least $k$.

The gaps $g_{i-1}=J_i-H_{i-1}-4$ must be nonnegative. While all internal heights are positive, a round appends a zero, leaves the internal cuts fixed and decreases each internal height by one. Thus the first uninterrupted string of shifts lasts exactly as many rounds as the least internal height. The maximum at width $D\ge8$ is $D-7$, attained only by the two widths $(D-4,4)$. For example, among the ten-bit solutions $744$ lasts one round and $756$ lasts three.

## Why the list is exhaustive

The last addition must increase the width. Its units digit is zero, so the two end digits of its input sum to $b$. The leading column overflows. Since the result is $bx$, all earlier terms have the starting width. It remains to force a cut representation. The following argument keeps the two sides of each addition together.

At position $i$ from the outside, let $S$ be the sum of the facing digits. In one addition let $a,f$ be the high carry outwards and low carry inwards at the preceding cut. Let $c,d$ be their counterparts at the next cut. The two output digits are $S+c-ba$ and $S+f-bd$. Read each of the four sequences of carries during the first $r$ additions as a binary integer, earliest bit first, to get $A,F,C,L$. Put $m=2^r$. Iterating the sum of the output digits gives

```math
S_r+b(A+L)=m S_0+C+F.
```

It is useful to keep $m$ and $b$ separate for the [general-base theorem](shift-rigidity.md). Here $m=b$. At a cut store the next high input digit, the previous low input digit, the two carry codes $A,F$ and the corresponding two final carry bits. The final column outputs must be the next high input digit and the previous low input digit, since the output is shifted by one position. This fixes the two boundary states, with zero digits outside the word.

Write $n=b-1$. The table gives every possible continuation on a successful path, up to simultaneous complementation. A prime complements the four digits in base $b$ and both carry bits in base two, and applies to all successors. Start in A and finish in E.

| State | Six entries | Successors |
|:---:|:---:|:---:|
| A | $(1,0,0,0,1,0)$ | B |
| B | $(0,0,0,0,0,1)$ | C′ |
| C | $(0,n,0,n,1,0)$ | C, D |
| D | $(0,0,0,0,1,0)$ | E, F |
| E | $(0,1,0,0,0,1)$ | G, A |
| F | $(1,1,0,0,1,1)$ | B |
| G | $(0,0,0,0,0,0)$ | G, A |

Here is one of the pruning steps. If $A=F=0$, no low carry can leave before the final addition, so $L=0$. The identity reduces to $S_r=bS_0+C$, and the last column fixes $S_0$. The exceptional branch out of C could initially give $(0,j,0,j,1,0)$ with $0<j<n$ and odd $j$. At that cut the identity forces $C=0$ for the next high code. The final pair sum must be $b+j$. A nonzero outgoing low code would force $S_r=n$ by the last incoming bit 1 and the zero high code. Thus the next state has both earlier codes zero, high digit $j$ plus its final high bit, and cannot continue. [ShiftEdge](../formal/ShiftEdge.lean) and [ShiftGraph](../formal/ShiftGraph.lean) give all the cases.

In the high stream, A or F starts a chunk. Each loop at C′ extends the gap by one. After D′ the path either goes straight to F′ or passes through E′ with possible loops at G′ before A′. The latter route adds a positive delay. Together these give exactly a nonnegative gap and a height one greater than the delay. After each chunk the roles are complemented. The actual low stream must reverse the high stream. By [unique decoding](../formal/CutDecode.lean) the inferred strip is symmetric. This proves the converse. See [path construction](../formal/ShiftClock.lean), [parsing](../formal/ShiftParse.lean) and [the certificate](../formal/ShiftCert.lean).

## Counting the inputs

Let $N_k(D)$ count $D$-digit starts with at least $k$ consecutive shifts. It vanishes for $D<7+k$. Otherwise set $u=\lfloor(D-7-k)/2\rfloor$. Then

```math
N_k(D)=\sum_{j=0}^{\lfloor u/(k+3)\rfloor}
  \binom{u+1-(k+1)j}{2j+1}.
```

For $2j+2$ chunks there are $j+1$ free gaps and $j$ free heights before the middle. Subtract $k$ from each height. The gaps, excess heights and half the middle excess rounded down sum to $u-(k+3)j$. This gives the binomial coefficient. Only $j=0$ and gap zero are possible when $k=D-7$, proving sharpness.

Equivalently the counts indexed by $u$ have generating function $1/((1-z)^2-z^{k+3})$. At 200 digits, 109,461,497,917,277,584,513 inputs meet the one-shift test, 313,094,736,680,283,703 survive two shifts and 2,895,837,265 survive ten. These count starting values. Some trajectories [merge](cut-meetings.md).

[ShiftHalf](../formal/ShiftHalf.lean), [ShiftCount](../formal/ShiftCount.lean) and [ShiftCensus](../formal/ShiftCensus.lean) prove an equivalent recurrence, a bijection with the integers counted and the sharp maximum. The [C++ test](../scripts/radix_certificate.cpp) checked all inputs of widths up to 32, 16, 10 and 8 in bases 2, 4, 8 and 16 respectively. Among 13,958,643,708 inputs it found 1,289, 26, 4 and 1 matches. [Python](../scripts/radix_certificate.py) checked each input and its duration against the construction. See [counts](../results/radix_certificate.json) and [proof replay](../results/radix_certificate_lean.json).

```sh
xmake -b radix_certificate
python3 scripts/radix_certificate.py --native build/native/radix_certificate --lean
```
