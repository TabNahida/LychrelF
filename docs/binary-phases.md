# Why modulo three governs the binary exception

**English** · [简体中文](binary-phases.zh-CN.md) · [Topic index](topics.md)

Here is the necessity argument for the [binary classification](binary-strips.md). Let $X$ be the low word and $Y$ the high word, indexed toward the center. Their least periods $u,v$ are coprime, with $v$ odd. It suffices to consider a single infinite walk. In a match of $4uv$ positions two of the five states at multiples of $uv$ coincide. Repeating the intervening part and shifting both starting phases gives such a walk.

## 1. Separate the two words

Write $S_i=2c_i+d_i$ using the two carry bits. At each column the common sum of the opposed input digits belongs to $\lbrace0,1,2\rbrace$.

```math
X_i+2c_{i+1}-c_i=Y_i+2d_i-d_{i+1},
\qquad S_{i+1}+S_i\equiv Y_i-X_i\pmod 3.
```

Equal zeros forbid $S_i\equiv2$ and equal ones forbid $S_i\equiv1$. Work modulo three. Choose $B_{i+1}=Y_i-B_i$ with period $v$. Such a choice exists because one odd cycle sends the initial value $b$ to $C-b$, with one fixed point. Set $A_i=B_i-S_i$. Then $A_{i+1}=X_i-A_i$.

For either potential, a zero exchanges residues 1 and 2 and fixes 0. A one exchanges 0 and 1 and fixes 2. If a periodic walk ever crosses between 1 and 2, it crosses both ways. Suppose all phases of the two walks can align independently.

- If both cross, choose equal zeros with $A=2,B=1$. The difference $B-A=2$ is forbidden.
- If only one crosses, choose equal zeros with $(A,B)=(1,0)$ or $(0,2)$, again forbidden.
- If neither crosses, every zero occurs at potential 0. At a zero followed by a one the one starts at 0, and another one must follow at 1. Align ones with $A=0,B=1$, also forbidden.

Thus independent phases are impossible. After $2u$ steps $A$ is translated by a fixed residue at even positions and by its negative at odd positions. In particular $6u$ is a period. If $3$ did not divide $v$, the Chinese remainder theorem would allow all phases. If $u$ were odd or the translation zero, $2u$ would already be a period, again impossible. See [carry algebra](../formal/BitTones.lean), [phase exclusion](../formal/BitPhases.lean) and [the nonzero translation](../formal/BitDrift.lean).

## 2. A repeated low bit forces period three

Suppose $X$ does not alternate. Shift and complement as needed to make its prefix `100` followed by $w$. Let $s$ be the translation at position zero divided by $2u$ modulo three. This division is valid since $3$ divides $v$. For each low position $i$ and high position $j$, align them by advancing $i$ by a multiple of $2u$. The low potential in that comparison is

```math
A_i+(-1)^i s(j-i).
```

Put $t=A_0+sj$ and $b=B_j$. Test the same high bit $y$ against the four low bits and their adjusted potentials. Discard either forbidden residue. Each surviving edge sends $(t,b)$ to $(t+s,y-b)$.

```math
\begin{array}{c|cccc}
i&0&1&2&3\\
X_i&1&0&0&w\\
&A_0+sj&1-t+s&t-1+s&1-t
\end{array}
```

For $(s,w)=(1,0),(1,1),(2,0)$ there is just one directed cycle of length 3 in each graph. For $(2,1)$ there are two disjoint cycles, both of length 3. In each case the high digits repeat after three steps on the eventual cycle. They are periodic from the start, so the equality holds everywhere. The [nine-state certificate](../formal/BitAnchor.lean) assigns nonincreasing ranks and checks uniqueness of the digit at fixed rank and phase.

## 3. Return to the low word

A nonconstant binary word of period three is a rotation of `001` or its complement. For each low bit, update three carry states against the three phases of `001` and rotate the states so that their phase labels are restored. This graph has $4^3=64$ vertices. Its cycles have lengths 2, 6 and 6. Each eventually repeating path reads a low word of period six.

The [64-state check](../formal/BitTriple.lean) stores six future bits at each cyclic state and verifies a one-bit rotation on every edge preserving rank. Periodicity extends that six-step equality to the full word. Coprimality now forces least period two, contrary to the repeated low bit. This proves [necessity](../formal/BitOdd.lean).
