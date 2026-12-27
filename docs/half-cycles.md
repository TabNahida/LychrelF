# Every infinite binary wait settles into a two-cycle

**English** · [简体中文](half-cycles.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** This answers the [remaining period question](binary-waiting-periods.md). Remove all outer `1…0` pairs after each successful wait. Every infinite trajectory of that partial map eventually has **least period two**. No larger primitive period occurs at any width. Equivalently, in the [binary affine test](slow-returns.md), success with any positive multiplier index $h$ is equivalent to success with $h=1$.

## 1. The middle of an integer

Consider a binary integer `10 C 00`. The middle $C$ has fixed width $m$ even if its first bit is zero. Write $B=2^m$, use $R_m$ for reversal in exactly $m$ bits and identify words with their values when doing arithmetic. Set

```math
u=C+R_m(C)-B,\qquad v=u+R_m(u)+1,\qquad G(C)=B+v.
```

Require $u\ge0$ before computing $v$ and require $v<B$. The result has $m+1$ bits. Two ordinary additions carry `10 C 00` first to `11 u 01`, then to `10 G(C) 00`. Under the schedule in the [minimum-growth theorem](binary-rate.md) every pair has this form. Write $E(C)=1 C 0$ for padding. Checking the two sums shows $G(E(C))=E(G(C))$ with equivalent domains. An infinite wait can therefore be tracked on words with the maximum number of such pairs removed.

## 2. A short proof of the width bound

The [earlier width bound](binary-waiting-half-rate.md) has a local proof using two triples. With two further waits available, a stripped word has at least three bits and its last bit is one. At lengths zero, one or two two successive waits are impossible. At larger lengths a zero at both ends fails $u\ge0$, and a leading one with a trailing zero would still be removable.

Let $H,L$ be the first and last three bits as integers, allowing overlap. Read a weight $w$ from row $H$ and column $L$ of this table.

| $H$ | 1 | 3 | 5 | 7 |
|---:|---:|---:|---:|---:|
| 0–3 | 0 | 0 | 0 | 0 |
| 4 | 0 | 1 | 0 | 1 |
| 5 | 0 | 1 | 0 | 2 |
| 6 | 1 | 2 | 1 | 2 |
| 7 | 1 | 1 | 1 | 1 |

A direct check uses two incoming bits $i,j$ at the high triple. In the first addition compute $s=H+R_3(L)+i$ and $t=(L+R_3(H))\bmod8$. Require $s\ge8$. The second gives

```math
p=(s\bmod 8)+R_3(t)+j,\qquad q=(t+R_3(s\bmod 8)+1)\bmod8.
```

Require $p<8$. Before stripping, the new triples are $(4+\lfloor p/2\rfloor,q)$. If no layer is removed the weight increases by at least one. If the old weight was two the only possible outputs are $(7,0),(7,2),(7,6),(6,6)$. Removing exactly one layer then leaves weight at least one. Removing two or more layers decreases length by at least three. In all cases **length minus weight never increases**. The [Lean check](../formal/HalfRank.lean) includes every carry choice.

Starting at middle width $m$, every stripped word considered has length $l\le m+2$. Encode its value $z$ by $\lfloor(2^l+z)/2\rfloor$. The missing bit is one, so the code is injective and below $2^{m+2}$. Two equal codes force a return after an even number of waits, since length parity flips at every wait. The unstripped words obey

```math
G^{2k}(C)=E^k(C),\qquad k\ge1.
```

## 3. Why a longer cycle must collapse

Compensate for growth by setting $X_i=E^{k-i}(G^{2i}(C))$ for $0\le i<k$, extended periodically. Every word has the same width and $G^2(X_i)=E(X_{i+1})$. We prove that all $X_i$ are equal. This is the step that rules out **every** higher period at once.

Read each word inward in opposite pairs. A gate $(A,F,a,f,z)$ specifies the high outgoing and low incoming carry of each of two additions, plus the next leading output bit. The initial gate is $(1,0,0,1,1)$. For an input pair with sum $s$, choose incoming high bits $i,j$ and solve the four binary column equations

```math
s+i=2A+H,\quad s+F=2L+l,\quad H+l+j=2a+Z,\quad H+l+f=2J+t.
```

The output sum is $z+t$ and the next gate is $(i,L,j,J,Z)$. Compose two gates for two waits. The initial output sum must be one because the output is padded. The [column lemma](../formal/HalfMove.lean) follows from fixed-width arithmetic. The [terminal rules](../formal/HalfStop.lean) handle both the empty word and one central bit.

A table row $(u,v,s,P,Q)$ gives adjacent vertex names on the time cycle, the current pair sum, and the two remaining gates. At the next digit depth, a further input sum $x$ produces output sum $t$ and gates $P',Q'$. This gives an arc from $(u,s)$ to $(v,t)$ labelled by $(x,P',Q')$. Every closed walk stays in a single strongly connected component. Rename its vertices and repeat on the shorter words.

The [generator](../scripts/half_panels.py) closes after **71 tables** with 2,677 rows. Lean recomputes all 8,403 inward transitions. Each either increases a rank or stays at equal rank and maps into a listed child table. In the latter case an inverse map recovers the previous vertex name and sum. Of 500 terminal transitions, 116 are loops and every other one strictly increases a terminal rank. Thus a closed walk at the center has constant labels. [Induction outwards](../formal/HalfFixed.lean) recovers the same opposite sums around the cycle. The first addition depends only on these sums, so all output words coincide. Removing the common padding proves $G^2(C)=E(C)$.

For the [finite horizon](../formal/HalfResult.lean), take $N=2^{m+2}$. Pairs numbered through $N+4$ force framed integers through sample $N+2$ by the three-delay lemma. This leaves two further waits for each stripped middle through sample $N$. The pigeonhole argument now applies without assuming an infinite schedule. The repeated middle yields a [finite affine certificate](../formal/HalfReturn.lean), hence the schedule continues forever.

[The checked table](../formal/HalfData.lean) · [Replay record](../results/half_cycles_lean.json) · [Counts and commands](binary-rate.md)
