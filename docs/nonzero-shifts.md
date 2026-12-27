# Every delay at every width from seven onward

**English** · [简体中文](nonzero-shifts.zh-CN.md) · [Topic index](topics.md)

For each $p\ge2$ there is **one base** in which, for every $D\ge7$, some $D$-digit $x$ has nonzero units, satisfies $T_b^p(x)=bx$ and avoids palindromes at all times $0\le i<p$. Seven is sharp even if the base can change with the width. The unique [shorter solution](short-shifts.md) with no earlier palindrome has six digits ending in zero.

Set $m=2^{p-1}$, $q=3m$ and $b=mq+q/2-1$. The first bases are 14, 53, 203, 791 and 3119. In the digit lists below $R$ denotes $D-8$ copies of $b-1$. Select one of the following words.

```math
\begin{aligned}
D=7:\quad & [1,0,q-1,b-2q,2q-2,b-2q,q]_b,\\
D\ge8:\quad & [1,1,q-1,b-q-1,R,b-2,b-2,b-q,q]_b .
\end{aligned}
```

For example, for two steps in base fourteen the seven-digit word $[1,0,5,2,10,2,6]$ passes through $[7,3,1,5,1,2,7]$ and gains a trailing zero. The longer words pass through $[7,10,4,6,R,6,3,9,7]$. The number of maximal digits can be chosen independently of the delay.

## Checking arbitrary lengths

Assume $p\ge3$. At the first addition the two forms give, respectively,

```math
\begin{aligned}
 &[q+1,b-2q,3q-2,b-4q,3q-3,b-2q,q+1],\\
 &[q+1,b-q+2,q-2,b-q-2,R,b-q-2,q-3,b-q+1,q+1].
\end{aligned}
```

For $2\le i<p$ set $z=(2q+3)2^{i-2}$ and $v=(2q-3)2^{i-2}$. The longer trajectory uses just one formula.

```math
[z,b-v,v-1,b-z,R,b-z-1,v-1,b-v,z-1].
```

Reversing and adding doubles both parameters until $2z=b+1$ and $2(z-v)=q$. The next step gives the original word followed by zero. The central run stays maximal at the intermediate steps because adding two maximal digits with incoming carry one emits the same digit and carry. A run of length zero passes the same carry directly.

The seven-digit word has one extra transition. For $2\le i<p-1$ it is

```math
[z,b-z-v,z+2v-1,b-2(z+v),z+2v-1,b-z-v,z-1].
```

At $i=p-1$ it becomes

```math
[z,z-v,2v-z-1,2(z-v)-1,2v-z,z-v-1,z-1].
```

One more addition gives the shifted word. At step one the inner digits break symmetry, and at every later intermediate step the outer digits differ by one. At $p=3$ the middle range of the seven-digit formula is empty. The identities concern only the finite segment before a shift.

Lean checks the [long form](../formal/LongShift.lean), [seven-digit form](../formal/SevenShift.lean) and [exact width threshold](../formal/ShiftWidths.lean) on natural numbers. The [Python function](../scripts/carry_records.py) `avoiding(p, d)` returns the base and digits. See the [replay instructions](carry-census.md).
