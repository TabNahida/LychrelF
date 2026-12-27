# Moving cuts in every power-of-two base

**English** · [简体中文](power-cuts.zh-CN.md) · [Topic index](topics.md)

Fix $b=2^r$ with $r\ge1$. One **round** is $R=r+1$ ordinary reverse-and-add steps. In the family below a round adds one digit. The internal boundaries can move independently. Every intermediate number is nonpalindromic, including the seed. This extends the [two-chunk construction](radix-shift.md) to arbitrarily many chunks.

## 1. Construct a seed

Write $n=b-1$. Choose an even number $m=2s\ge2$ of chunks of widths $a_i\ge3$. In odd positions write $`10\,n^{a_i-2}`$ and in even positions write its digitwise complement $`[b-2,n]\,0^{a_i-2}`$. Powers in words mean repetition and each bracketed entry occupies one digit. Concatenate the chunks to get $X$.

Let $H_i$ be the total width of the first $i$ chunks and $J_i$ that of the last $i$. Thus $H_0=J_0=0$ and $H_m=J_m=D$. Compute

```math
h_i=1+H_i-J_i,\qquad
g_{i-1}=J_i-H_{i-1}-4,\qquad
w_i=a_i+a_{m+1-i}.
```

Here $h_0=h_m=1$. Require **all** $h_i,g_{i-1}\ge0$ and $w_i\ge7$ for $1\le i\le m$. These are sufficient conditions for strict Lychrel behavior. After one round the new width is $D+1$ and the new internal cuts are

```math
H'_i=\max(H_i,J_i),\qquad 1\le i<m.
```

For example, take $(3,4,3,4)$ in base four. The successive values are

```math
10323001032300 \ \to\ 11312011131201 \ \to\ 22131122213112
\ \to\ 103323010332300 .
```

The last word has widths $(4,3,4,4)$. In binary the same two vectors are linked in two steps. See [first meetings](cut-meetings.md) for when different seeds coalesce, and [exact counts](cut-counts.md) for how many different numbers survive at any time.

## 2. Why the conditions persist

Both the heights $h_0,\ldots,h_m$ and gaps $g_0,\ldots,g_{m-1}$ are palindromic lists. Conversely, from any such lists with the stated endpoints we recover the widths by

```math
a_i=3+g_{i-1}+h_i,\qquad
a_{m+1-i}=3+g_{i-1}+h_{i-1},\qquad
w_i=6+2g_{i-1}+h_{i-1}+h_i.
```

Only a zero gap between two zero heights would violate the last bound. Set $c(h)=0$ for $h=0$ and $c(h)=1$ otherwise. Under the cut rule, keep the two endpoint heights at 1 and update the rest by

```math
h'_i=|h_i-1|,\qquad
g'_{i-1}=g_{i-1}+c(h_{i-1})+c(h_i)-1 .
```

The gap formula includes both ends. Every new gap is nonnegative, and two new zero heights require old heights 1 and 1, making the new gap positive. The outer pair gains one digit, and all inner $w_i$ are unchanged. These are the conditions used by [CutShape.lean](../formal/CutShape.lean).

## 3. All intermediate digits

For $t=1,2,4,\ldots,b/2$ define $W(t)$ as follows. Start with $[t,t]$ and end with $[t-1,t]$. Between them put the $m$ gaps in order, alternately filled with 0 and $n$, starting with 0. At boundary $i$ between gaps insert $M_{h_i}(t)$ if $i$ is odd, and its complement otherwise. The marks are

```math
\begin{aligned}
 M_h(t)&=[b-t,n-t]\,n^{h-1}\,[n-t,n-t] &&(h\ge1),\\
 M_0(t)&=[b-t,n-2t,n-t] &&(2t<b),\\
 M_0(t)&=[t-1,n,t-1] &&(2t=b).
\end{aligned}
```

In particular a height zero at the last phase needs its own carry. Let $V$ read a fixed-width word as an integer, and let $M^*$ reverse the whole word, including zeros. Direct substitution gives

```math
\begin{aligned}
V(M_h)+1&=(b+1)((b-t)b^{h+1}-t),\\
V(M_h)+V(M_h^*)-(b^{h+3}-1)
&=\begin{cases}
V(M_h(2t))+1 & (2t\le b/2),\\
-(b+1)b^{c(h)} & (2t=b).
\end{cases}
\end{aligned}
```

The identities also handle empty gaps. For a precise way to assemble them, write $I$ for the middle of $W(t)$. Mirrored gaps are complementary. Thus the excess $E=V(I)+V(I^*)-(b^{|I|}-1)$ is the alternating sum of the second line above over all marks, each multiplied by the base power for its suffix length. For $2t\le b/2$ the sum telescopes to the value of the middle at $2t$ plus one. For $2t=b$ each exponent is the suffix length plus $c(h)$, which equals the updated suffix length after that boundary. This gives the alternating chunk expansion of the next seed.

To check the entrance directly, put $A_i=b^{D-H_i}$, $B_i=b^{D-J_i}$ and $\epsilon_i=(-1)^{i+1}$. All sums below run over the internal cuts. Each ordinary chunk of length $a$ has value $(b+1)b^{a-2}-1$. Alternating the complements gives

```math
\begin{aligned}
 V(X)&=\frac{b+1}{b^2}\left(b^D-\sum_i\epsilon_i A_i\right),\\
 V(X^*)&=(b^2-1)\left(\sum_i\epsilon_i B_i-1\right),\\
 V(W(t))&=(b+1)\left(tb^{D-2}+t-b+
 \sum_i\epsilon_i((b-t)B_i-tA_i/b^2)\right).
\end{aligned}
```

Adding the first two lines gives the third at $t=1$. This proves the complete round. The ends of $X$ differ, and in $W(t)$ the second and penultimate digits differ. The [Lean proof](../formal/CutFamily.lean) applies these identities to ordinary natural numbers with no padding of the input. Its parameter `r` is one less than the exponent used on this page.
