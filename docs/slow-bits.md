# Why one graph works for all powers of two beyond binary

**English** · [简体中文](slow-bits.zh-CN.md) · [Topic index](topics.md)

The [two-round graph](slow-graph.md) has 44 live states in base four. We show that replacing its four digit values by $0,1,b-2,b-1$ in order gives the complete live graph at every $b=2^r$ with $r\ge2$. Apply the replacement also to the integers encoding $r$-bit carry strings. Leave single carry bits unchanged.

## 1. A finite test of the column equations

Use the notation of the graph, with $J$ in place of $D'$ for the low outgoing carry code. Let $e=H+E-A-J$. Since $S=C+F+be$ and both $S$ and $C+F$ are between zero and $2b-2$, only $-1,0,1$ are possible. The three equations become

```math
L-f-F-C=(e-d)b,\qquad L-f+c-Y=(a-d)b,\qquad
H+E-A-J=e .
```

After choosing the final carry bits and $e$, read all $r$-bit fields in parallel from the least significant bit. Propagate one signed binary carry per equation. At each position the input bit of $E$ is free, and the bits of $C,Y,J$ are forced. Finish with the carries $e-d,a-d,0$.

## 2. Test every intermediate digit range

At ordinary addition $i$ counting from zero, take $t=r-1-i$. The four bits of $A,J,C,F$ at position $t$ are $u,v,k,l$. The already read parts of $A,J$ have $t$ bits each. Let $C_0,F_0$ be the unread prefixes above position $t$, each with $i$ bits. Define

```math
M=\frac{(A\mod 2^t)+(J\mod 2^t)+e+1}{2^t},\qquad
\delta=C_0+F_0-(2^i-1).
```

The pair sum $q_i$ before the addition follows by unrolling the preceding $i$ doublings and substituting $H+E=A+J+e$. This yields

```math
q_i=(u+v+M)b/2-1+\delta.
```

Require both $q_i+k-ub$ and $q_i+l-vb$ to be digits. We have $0\le M\le2$ and $|\delta|\le2^i-1$. Each nonzero distance of $M$ from an integer is at least $2^{-t}$, worth $2^i$ in the formula. This leaves only the following boundary tests.

* For $u\ne v$, require $M=1$, $\delta=0$ and $(k,l)=(u,v)$.
* For $u=v$ and $M=0$, require $\delta>0$ or $\delta=0$ with $k=l=1$.
* For $u=v$ and $M=2$, require $\delta<0$ or $\delta=0$ with $k=l=0$.
* For $u=v$ and $0<M<2$, accept.

Start at $M=1+e$ and update to $(M+u+v)/2$. Once fractional, it stays fractional. Thus four values suffice. Only the sign of $\delta$ is needed. Appending $k,l$ to the unread prefixes would give $2\delta+k+l-1$. Its sign is unchanged for nonzero $\delta$. At zero the sign becomes $k+l-1$. Keep the set of signs consistent with the previous set under this relation, starting with all signs and requiring equality for empty prefixes at the end.

## 3. Check that a path cannot leave and return

The [checker](../scripts/slow_graph.py) represents a state by a header of four single bits and a word of six-bit columns. In every proposed state the lowest column is followed by one or more copies of a fixed column. For each pair among the 44 states, `arc` repeats the high column until its finite set of controls repeats. This decides every possible $r\ge2$ at once. The same procedure with the center equalities gives the stops. It checks all 1,936 potential edges and 44 stops.

This alone would miss paths through other states. Build the regular language of all 44 templates for all exponents. Using the same bit rules, `post` forms the exact set of successors by a finite automaton. On the first step remove every template from the output. At each subsequent step check that no current word can stop, and keep **all** successors, including any reentry. After trimming the successive automata the numbers of accepting states are

```math
36,\quad 24,\quad 16,\quad 4,\quad 0 .
```

Since every template has a continuation to a stop, reentry would preclude extinction. Thus the graph contains every successful path. The [saved report](../results/slow_returns.json) also gives the intermediate state and edge counts.
