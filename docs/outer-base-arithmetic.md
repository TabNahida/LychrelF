# An arithmetic classification of the outer-shell bases

The outer equations in [the base-26 analysis](base26-core-analysis.md)
have an exact characterization by powers of $-2$ modulo $2b+7$.
This replaces a separate carry-graph search for each base with a small
arithmetic criterion. It also proves that **every successful base** has
one shortest outer word followed only by maximum-digit padding, and gives
an explicit infinite sequence of successful bases.

These are theorems about the specified **outer architecture**. An infinite
compatible core orbit is still required to obtain a Lychrel construction.
No assertion of novelty is made. The proofs below are mathematical
derivations; the computations are reproducible checks, not formal
theorem-prover certificates.

## 1. The classification theorem

Odd bases admit no such outer shell. For an even base $b\ge2$, put

$$
M=2b+7,\qquad q=-2\pmod M,\qquad
H=\langle q\rangle\subseteq(\mathbb Z/M\mathbb Z)^\times,
\qquad L=\operatorname{ord}_M(q).
$$

The modulus need not be prime. The subgroup $H$ is cyclic by its
definition, even when the full unit group is not cyclic.

If $3\notin H$, no outer shell exists. Otherwise let $k$ be the unique
integer $0\le k<L$ satisfying $q^k\equiv3\pmod M$. Then

$$
\boxed{\text{An outer shell exists}
\iff -1\notin H\ \text{or}\ k>L/2.}                       \tag{1}
$$

When it exists, its minimum prefix width is

$$
\boxed{a_{\min}=L-k,}                                      \tag{2}
$$

and its complete prefix language is

$$
\boxed{U=U_{\min}(b-1)^j,\qquad j\ge0.}                    \tag{3}
$$

The words $V,P,Q$ are determined by $U$ and the original equations.
Here $(b-1)^j$ means a word of $j$ maximum digits, not an integer power.

Examples illustrate why subgroup membership alone is insufficient:

| Base $b$ | $M$ | $L$ | $k=\log_q3$ | $\log_q(-1)$ | Result |
| --- | --- | --- | --- | --- | --- |
| 2 | 11 | 5 | 3 | absent | width 2 |
| 6 | 19 | 9 | absent | absent | no shell |
| 8 | 23 | 22 | 8 | 11 | no shell |
| 12 | 31 | 10 | absent | 5 | no shell |
| 14 | 35 | 12 | 5 | absent | width 7 |
| 20 | 47 | 46 | 42 | 23 | width 4 |
| 24 | 55 | 20 | 13 | absent | width 7 |
| 26 | 59 | 29 | 21 | absent | width 8 |
| 36 | 79 | 78 | 49 | 39 | width 29 |

The proof proceeds by solving the carry automaton **backward**, handling
its exceptional states, and conjugating the resulting recurrence to
multiplication modulo $M$.

## 2. Solving all relevant predecessor equations

Use the state convention from [the carry-language proof](outer-carry-language.md).
For a middle-column transition, write the source as $(A,E,D,F)$ and the
target as $(a,e,d,f)$. The two derived digits $B,Q$ obey

$$
\begin{aligned}
B&=b-1+bE-2A-e,\\
Q&=B+A+D-bd,\\
a&=b-1+bF-A+Q-f.
\end{aligned}                                                \tag{4}
$$

Write $b=2h$ and set $g=a+f+1$. Eliminating $B,Q$ gives

$$
B=g+b(d-F-1)-D,\qquad Q=A+g-b(F+1).                          \tag{5}
$$

Assume $e\in\{0,1\}$ and $1\le g\le b-1$. Since $B$ is a digit and
$D\in\{0,1\}$, equation (5) forces

$$
F=d-1,\qquad B=g-D.
$$

Equation (4) then becomes

$$
2A=b-1+bE-e-g+D.
$$

Because $b$ is even, parity fixes

$$
D=1-((e+g)\bmod2),\qquad
A=\left\lfloor\frac{b-e-g}{2}\right\rfloor+hE.              \tag{6}
$$

The first summand in $A$ lies between zero and $h-1$, so the digit
constraint excludes $E=2$. Moreover

$$
Q=\left\lfloor\frac{b-e+g}{2}\right\rfloor+hE-bd,
$$

whose first term lies between $h$ and $b-1$. Thus $Q$ is a digit
**exactly when $E=d$**. Every such interior target has the unique
predecessor

$$
\boxed{\left(
\left\lfloor\frac{b-e-g}{2}\right\rfloor+hd,
d,\ 1-((e+g)\bmod2),\ d-1\right).}                         \tag{7}
$$

This is a complete predecessor calculation, not a choice of one
convenient branch. It implies that interior backward states enter the
three-variable set

$$
\mathcal M=\{(a,e,d,e-1):0\le a<b,\ e,d\in\{0,1\}\}.
$$

On this set, $g=a+e$, so (7) simplifies to

$$
\boxed{
a'=h(1+d)-e-\lceil a/2\rceil,\qquad
e'=d,\qquad d'=1-(a\bmod2).
}                                                            \tag{8}
$$

## 3. Accepting states and every boundary exception

The two accepting states are

$$
S=(h-1,0,0,0),\qquad T=(b-1,1,0,0).
$$

The unique predecessor of $S$, obtained from (7) with $g=h$, is

$$
s_0=(\lfloor h/2\rfloor,0,1-(h\bmod2),-1).                  \tag{9}
$$

For states in $\mathcal M$, the only exceptions to the interior
condition are $g=0$ and $g=b$. They must be retained in the proof:

| Target | All middle predecessors |
| --- | --- |
| $Z_0=(0,0,0,-1)$ | none |
| $Z_1=(0,0,1,-1)$ | $Z_1$ and $W=(h,1,1,-1)$ |
| $D_+=(b-1,1,1,0)$ | none |
| $T=(b-1,1,0,0)$ | $S$ and $T$ |

For completeness, these follow directly from (5). At $g=0$, a legal
$B$ requires either $D=0,F=d-1,B=0$ or
$D=1,F=d-2,B=b-1$. The first option fails the parity or $Q$ condition;
the second is possible only for $d=1,F=-1$, and then $2A=bE$ gives
exactly $Z_1$ and $W$. At $g=b$, the analogous possibilities are
$D=0,F=d,B=0$ or $D=1,F=d-1,B=b-1$. The first gives $S,T$ when
$d=0$; the other cases fail the digit or parity condition.

The off-set state $W$ has $e=1,g=h$, so it again has a unique
predecessor by (7). Its predecessor lies in $\mathcal M$. Therefore
this table, $S$, and the interior rule exhaust the full backward
closure of the accepting states. States with doubling carry two
cannot enter an omitted branch.

## 4. A single scalar recurrence

For a state in $\mathcal M$, define

$$
Y=2a+4e-d,\qquad A_b=2b-2,\qquad M=2b+7.
$$

Substituting (8), using $d\equiv Y\pmod2$, gives

$$
\boxed{Y'=G_b(Y)=\frac{A_b-Y+M(Y\bmod2)}2.}                 \tag{10}
$$

The scalar need not encode a state injectively. This causes no
ambiguity: $d$ is its parity, $a+2e=(Y+d)/2$, and (8) determines
the entire predecessor from these quantities. The specified start
state (9) fixes the actual digit path.

Equation (9) has scalar

$$
Y_0=h-1.                                                     \tag{11}
$$

For $b\ge4$, the only special initial transitions lying in
$\mathcal M$ enter

$$
I_0=(b-1,0,0,-1),\qquad I_1=(b-3,1,0,0).
$$

Both, and only those states, have scalar $A_b$. To see completeness,
the special transition gives $d=0$ and $a=b-2-e-f$; setting
$f=e-1$ yields precisely these two possibilities. The other
backward states cannot be special initial entries: $W,Z_1$ have
$d=1$, $Z_0$ and $T$ fail the initial digit equation, and $S$ is an
initial entry only in base two.

The boundary scalars are

$$
Y(Z_0)=0,\quad Y(Z_1)=-1,\quad Y(D_+)=2b+1,\quad Y(T)=2b+2.
$$

From $Z_1$, ignoring any repetitions of its self-loop, the two-edge
backward branch $Z_1\to W\to\mathcal M$ arrives at

$$
Y=3h+2.                                                      \tag{12}
$$

Thus a naive rejection at $Y=-1$ needs a proof; it cannot be justified
merely by saying the scalar is outside its usual range.

### 4.1. Why the exceptional branch never creates a shell

Define the involution

$$
J(Y)=2b+1-Y.
$$

Its constant is odd, so the parities of $Y,J(Y)$ are opposite.
Direct substitution into (10) proves the exact integer identity

$$
\boxed{G_b(J(Y))=J(G_b(Y)).}                                 \tag{13}
$$

Also $J(Y_0)=3h+2$ and $J(-1)=2b+2$. Suppose the regular backward
orbit first reaches $-1$ before reaching an initial entry or any other
terminal state. After the exceptional branch (12), it follows the
$J$-image of its previous orbit and ends at $T$.

That reflected segment cannot hit the desired scalar $A_b$: this
would require the original segment to contain $J(A_b)=3$, but

$$
G_b(3)=2b+1
$$

is already a dead state, contradicting the first arrival at $-1$.
Nor can the reflected segment encounter another exceptional branch:
the original segment contains neither zero nor $T$. Once at $T$,
the only backward possibilities are its self-loop and a return to
$S$, whose predecessors have already been explored. Repeating the
$Z_1$ or $T$ loops cannot create a new initial entry.

This proves that the exceptional branch is always unsuccessful.

### 4.2. Exact scalar decision procedure

For every even $b\ge4$:

1. Start at $Y=b/2-1$.
2. Accept on reaching $Y=2b-2$.
3. Reject on reaching zero, leaving $[0,2b]$, or repeating a scalar.
4. Otherwise replace $Y$ by $G_b(Y)$ and continue.

The only exits from that interval are $-1,2b+1,2b+2$, already
covered above. Zero can only be reached from the target, because
$G_b(Y)=0$ forces $Y=A_b$. Repeated scalars also repeat the
deterministic predecessor dynamics and cannot reveal a new initial
entry. Hence this finite procedure is necessary and sufficient.

In base two, $S=(0,0,0,0)$ is reached by the special initial
transition itself, yielding $U=10$. Its subsequent padding is handled
by $T$ as usual.

For example, the scalar orbit in base 26 is

$$
12\to19\to45\to32\to9\to50=A_{26}.
$$

The corresponding backward states, including the accepting end, are

$$
\begin{aligned}
S&=(12,0,0,0),\\
s_0&=(6,0,0,-1),\\
s_1&=(10,0,1,-1),\\
s_2&=(21,1,1,0),\\
s_3&=(14,1,0,0),\\
s_4&=(5,0,1,-1),\\
s_5&=(23,1,0,0)=I_1.
\end{aligned}
$$

Reversing those digit labels and prepending the forced leading one
recovers `1N5ELA6C`.

## 5. Why the complete language is always a single prefix plus padding

If a backward path from $S$ reaches an initial entry, it never needs
an exceptional branch: Section 4.1 proves that such a branch cannot
succeed. Before the hit, every predecessor is unique. After the hit,
$G_b(A_b)=0$, and $Z_0$ has no predecessor. Thus there is exactly
one path from a special initial entry to $S$, with no cycle on it.

All paths to $T$ must first pass through $S$, except for repetitions
of the loop at $T$. Therefore the accepted words are precisely this
one word ending at $S$, followed by zero or more digits $b-1$.
This proves (3) for **all bases**, extending the earlier finite-range
language classification. In base two the unique initial entry at $S$
gives the same conclusion directly.

If $n$ regular scalar transitions are needed to go from $Y_0$ to
$A_b$, the word contains the initial digit, $n+1$ backward-chain
digits, and the final digit of $S$. Consequently

$$
a_{\min}=n+3\qquad(b\ge4).                                  \tag{14}
$$

## 6. Conjugacy to powers of minus two

Set

$$
Z=3Y-A_b.
$$

Equation (10) gives

$$
2Z'=-Z+3M(Y\bmod2),\qquad Z'\equiv-2^{-1}Z\pmod M.          \tag{15}
$$

At the start, $Z_0=-(h+1)\equiv3\cdot4^{-1}\pmod M$.
The previously proved obstruction $3u\equiv1\pmod{b-1}$ excludes
$b\equiv1\pmod3$, exactly the case $3\mid M$. In that case
$3\notin H$ anyway, since every element of $H$ is a unit.
For the remaining bases, scale (15) by $4\cdot3^{-1}$ to obtain
the orbit $q^{-n}$ starting at one.

The target and the three rejecting exits have the following images:

| Scalar $Y$ | $Z\pmod M$ | $4\cdot3^{-1}Z\pmod M$ |
| --- | --- | --- |
| $A_b=2b-2$ | $-18$ | $-24=3q^3$ |
| $-1$ | $6$ | $8=-q^3$ |
| $2b+1$ | $-9$ | $-12=-3q^2$ |
| $2b+2$ | $-6$ | $-8=q^3$ |

The scalar procedure is therefore exactly the question whether
$q^{-n}$ reaches $3q^3$ before the three forbidden residues.
There is no hidden reduction ambiguity: the allowed scalar interval
has length less than $M$, and a step out of it can only reach the
three listed exits.

### 6.1. Deriving the subgroup and order test

If the target belongs to $H$, then $3\in H$; conversely that
membership places the target in $H$. Suppose $3=q^k$ with
$0\le k<L$. For even $b\ge4$, $M\ge15$ and $M\equiv3\pmod4$.
The cases $k=0,L-1,L-2,L-3$ are impossible: they would respectively
force $M$ to divide $2,7,11,25$. Therefore

$$
1\le k\le L-4.
$$

The first target time is consequently

$$
n_* = L-k-3.                                                 \tag{16}
$$

If $-1\notin H$, neither $8=-q^3$ nor $-12=-3q^2$ lies in $H$.
The remaining forbidden residue $-8=q^3$ first occurs at $L-3$,
strictly after (16). Hence every such base with $3\in H$ succeeds.

If $-1\in H$, its exponent is $j=L/2$, the unique element of
order two in the cyclic group $H$. Here $j\ge4$: smaller exponents
would make $M$ divide $1,5,$ or $7$. The forbidden residue $8=-q^3$
first occurs at $j-3$. Reaching the target before it requires

$$
L-k-3<j-3\iff k>j.
$$

This condition is also sufficient. Write $k=j+t$ with
$1\le t\le j-4$. Then the target time is $j-t-3$, whereas the
remaining forbidden residue $-12=q^{j+k+2}$ first occurs at
$2j-t-2$, strictly later. The residue $-8$ is later as well.
This proves (1). Combining (14) and (16) proves (2).

Base two checks directly: $M=11$, $L=5$, $k=3$, and $-1\notin H$,
so (1) and (2) also give its known width-two word.

## 7. An explicit infinite family of outer-shell bases

For every integer $m\ge1$, let

$$
\boxed{b_m=3\cdot2^{2m-1}-4.}                               \tag{17}
$$

These bases all admit an outer shell, and its minimum width is exactly
$2m$. The first bases are

$$
2,\ 20,\ 92,\ 380,\ 1532,\ 6140,\ 24572,\ 98300,\ldots.
$$

For $m\ge2$, set $a=2m$. Then

$$
M=2b_m+7=3\cdot2^a-1,
\qquad 3q^a\equiv1\pmod M.
$$

No positive exponent $s<a$ has $3q^s\equiv1$: the nonzero integer
$3(-2)^s-1$ has absolute value strictly below $M$. Likewise no
$1\le s\le a$ has $q^s\equiv-1$, since
$0<|(-2)^s+1|<M$. Thus $a=L-k$ is the first inverse-three exponent,
and if $-1$ occurs at all its exponent $L/2$ is greater than $a$.
The arithmetic criterion proves existence and the claimed minimum
width. The case $m=1$ is base two.

### 7.1. Closed digit formulas and a direct carry proof

There is also an explicit shortest word. In most-significant-first
positions $A_0,\ldots,A_{2m-1}$, for $m\ge2$ set

$$
\begin{aligned}
A_0&=1,\\
A_{2j+1}&=b-3\cdot4^j &&(0\le j\le m-2),\\
A_{2j}&=3\cdot2^{2j-1}-1 &&(1\le j\le m-1),\\
A_{2m-1}&=b/2-1.
\end{aligned}                                                \tag{18}
$$

For example, the shortest words in bases 20, 92, and 380 are the
digit arrays

```text
base 20:  [1, 17, 5, 9]
base 92:  [1, 89, 5, 80, 23, 45]
base 380: [1, 377, 5, 368, 23, 332, 95, 189]
```

To verify (18) directly, after the special initial transition define
the alternating states

$$
O_j=(b-3\cdot4^j,1,0,0),\qquad
E_{j+1}=(6\cdot4^j-1,0,1,-1).
$$

The special transition enters $O_0$. For $r=4^j$, the transition
$O_j\to E_{j+1}$ has

$$
B=6r-1,\qquad Q=3r-1.
$$

For $j<m-2$, the transition $E_{j+1}\to O_{j+1}$ has

$$
B=b-12r,\qquad Q=b-6r.
$$

All of these are legal digits in their indicated ranges. At the last
even state, $E_{m-1}=(h/2,0,1,-1)$ with $h=b/2$ even. Its transition
to the accepting state $S$ uses

$$
B=h-1,\qquad Q=3h/2,
$$

which are again legal digits. Substituting these values into all three
equations (4) verifies every carry. This constructs the stated word;
the arithmetic argument above proves its minimality. For $m=1$, use
the separate initial transition producing `10`.

More generally, a shell of minimum width $a$ necessarily satisfies

$$
2b+7\ \mid\ 3(-2)^a-1.                                     \tag{19}
$$

This suggests a second systematic search direction: enumerate suitable
divisors of $|3(-2)^a-1|$ and apply (1), instead of scanning consecutive
bases. Equation (19) alone is not sufficient; the forbidden-boundary
condition must still be checked.

## 8. Reproducible validation

The implementation is
[`scripts/probe_outer_bases.py`](../scripts/probe_outer_bases.py), and
the saved report is
[`results/outer_base_arithmetic_bases2_20000.json`](../results/outer_base_arithmetic_bases2_20000.json).
Reproduce it with

```bash
python3 scripts/probe_outer_bases.py \
  --max-base 20000 \
  --automaton-max-base 500 \
  --predecessor-max-base 64 \
  --family-max-m 8 \
  --output results/outer_base_arithmetic_bases2_20000.json
```

The report records:

- Agreement of the subgroup criterion and scalar recurrence for all
  19,999 bases from 2 through 20,000. Exactly 1,846 admit outer shells.
- Agreement with the complete forward carry automaton for all 499
  bases from 2 through 500, including shortest words and complete
  languages whenever a shell exists.
- Equality of 4,288 predicted predecessor sets with exhaustive full-state
  predecessor sets in every even base through 64. This includes both
  exceptional boundary branches and the off-set state $W$.
- 195 direct integer checks of the original four outer equations,
  covering successful bases through 500, the first eight examples of
  (17), and padding lengths zero, one, and seven.

The largest minimum width among the surveyed successful bases is
18,917 in base 19,682. This illustrates why bounded-width enumeration
can miss outer shells even at moderately sized bases. Every base
classification here covers all widths; only the displayed range of
bases is finite.

The broader result remains deliberately limited: infinitely many bases
support this outer mechanism, but the existence of a suitable core in
those bases is a separate mathematical question. Equations (17)--(18)
provide a structured supply of exact shells for that next investigation.
