# When can two successive shifts have different delays?

**English** · [简体中文](shift-rigidity.zh-CN.md) · [Topic index](topics.md)

Use ordinary reverse-and-add $T_b$ in **any** integer base $b\ge2$. Suppose a positive starting value visits its next two one-digit shifts. Allow arbitrary positive delays $p,q$.

```math
T_b^p(x)=bx,\qquad T_b^q(bx)=b^2x .
```

Such an $x$ exists **if and only if** one of the following holds.

| Base | Delays | What follows for every witness |
|---|---|---|
| $b=2^r$, $r\ge1$ | $p=q=r+1$ | The start is a strict Lychrel number. [All solutions](shift-certificate.md) have internal heights at least two. |
| $b=2^q-1$, $q\ge2$ | $p=1$ followed by $q$ | The orbit never visits $b^3x$. The start can still reach a palindrome. |

Consequently **three successive shifts at any delays** certify a strict Lychrel number and force the three delays to agree. One shift is enough if $b^2$ already divides $x$. Decimal has neither kind of certificate. This leaves open the existence of decimal Lychrel numbers.

## The exception is real

For $b=2^q-1$ use the five digits $[1,0,b-1,b-2,b-1]$. One addition appends a zero. For $0\le j<q$, the digits $j$ steps later, with $t=2^j$, are

```math
[t,0,b-t,b-t-1,b-1,t-1].
```

At $t=2^{q-1}$ the next addition appends the second zero to the original word. In base three the example $x=(10212)_3=104$ visits 312 at step 1 and 936 at step 3, then reaches a palindrome at step 16. In base seven the corresponding $x=(10656)_7=2736$ reaches a palindrome at step 12.

## How the first three digit pairs force the base

Write $M=2^{p-1}$ and $N=2^{q-1}$. The last step of a shift must overflow, since its units digit is zero. All earlier widths are unchanged. The leading digit of the original input is 1. Let $d$ be the units digit of $x$, and let $h$ and $u$ be its second and third digits from the high end, taking absent digits to be zero.

Apply the [carry identity](shift-certificate.md#why-the-list-is-exhaustive) to the outer pair for each input. No earlier carry leaves the units column. For the first and second shifts respectively this gives

```math
b=M(1+d)+A,\quad 0\le A<M,\qquad
b=N+B,\quad 0\le B<N .
```

Here $A,B$ are the binary codes of the high carries from the next pair. For both shifts $h$ is the high carry into the leading column on the final step, hence zero or one. At the second pair of $bx$ the final low output is zero, with incoming carry one. The pair sum must be $b-1$. Thus $(h,u)$ is either $(0,b-1)$ or $(1,0)$. This also rules out width one for $x$. At the corresponding pair of $x$ the final low output is $d$ and the high output is again $u$. The following three cases exhaust the column equations.

**1. The units digit is zero.** Both $M$ and $N$ are the largest power of two at most $b$. The second shift starts at a multiple of $b^2$. For a shift from any such input the second pair starts with sum at most 1. Before addition $i+1$ it is at most $2^{i+1}-1$ as long as the low side has no incoming carry. If $N<b$, even adding an incoming high carry never produces an early high carry out. Hence $B=0$, forcing $N=b$. This proves the one-shift criterion for multiples as well.

**2. The units digit is maximal and $h=0$.** The first identity gives $M=1$. The second pair of $bx$ starts and ends with sum $b-1$ before the final step. At this sum and with no incoming low carry, it either stays there by passing the high carry or jumps to $2b-2$. A jump is irreversible in the available time. The deficit from $2b$ at most doubles per step, so after a jump the final deficit is at most $N\le b$, too small. All bits of $B$ are one, giving $b=2N-1$.

**3. The units digit is 1 and $h=1$.** Here $2M\le b<3M$, so $N=2M$. At the second pair of $bx$ the sum starts at 2. Before the last of the $q-1$ early additions every high carry out is zero, by the bound $3\cdot2^i-1$ on the sum after $i$ steps. Consequently $B$ is zero or one. Zero would make the sum at least $2N$ instead of $b-1$. Thus $B=A=1$ and $b=2M+1$. On that last early addition a single high carry leaves the pair, no low carry leaves it and the high incoming code is also 1. Indeed the preceding sum is at least $2M$ and at most $3M-1$. With both carries the new sum would be below $b-1$.

Now let $v$ be the second digit of $x$ from the low end. Compare the second pair of $x$ to the third of $bx$. Both have early high code 1, early low code zero and sum $b$ just before the final addition. Their outgoing low codes must also be 1. Otherwise a lone high carry on the last early addition leaves sum $b-1$. The carry identity would require

```math
M(1+v)\le 3b<M(2+v),\qquad 2Mv\le 3b<2M(v+1).
```

The first inequality forces $v\ge5$ and the second forces $v\le4$. This contradiction finishes the proof. To rule out a third shift in case 2, apply case 1 to the last two shifts starting at $bx$.

[ShiftDetect](../formal/ShiftDetect.lean) proves the multiple test. [ShiftPrefix](../formal/ShiftPrefix.lean) and [ShiftRigidity](../formal/ShiftRigidity.lean) prove necessity for arbitrary delays. [ShiftMersenne](../formal/ShiftMersenne.lean) supplies both directions of the existence theorem and checks the ternary counterexample. [Replay instructions](shift-certificate.md#counting-the-inputs) cover all four files.
