# Exact exclusion of positive repetitions of the base-51326 terminal self-loop

**English** · [简体中文](base51326-self-loop.zh-CN.md) · [Topic index](topics.md)

The previously unresolved `11110011` self-loop on the shortest saved
base-51326 core admits **no positive number of inserted repetitions in
any integer base**. Its retained odd-center equation has an integer
base only at zero insertions, where the base is 51326.

The [earlier pumping analysis](width15-carry-pumping.md) reduced the
problem to two target values of an integer recurrence. This note solves
both target equations for every nonnegative index. A three-state
modular orbit excludes one target. An eight-state orbit and an
elementary matrix lifting lemma prove that the other occurs only at
index zero. No larger finite recurrence search is needed.

All earlier reports remain frozen. This note and its two scripts and
two result files form a separate certificate package.

## 1. The exact remaining arithmetic problem

Keep the shortest carry prefix

```text
10011110, 01101001, 10010011, 01100011,
11000010, 11000001, 11010011, 11110011
```

and repeat the final carry state `11110011` exactly $n\ge0$ additional
times before imposing the immediate odd center. At that state the
coordinate map is

```math
p'=\frac{-3p-2t+7b-7}{4},\qquad
t'=\frac{p-2t+b-1}{2},
```

and the center residual is $4t-p-b+1$. The original prefix gives

```math
p_0=\frac{64361b+80466}{65536},\qquad
t_0=\frac{16237b+8282}{32768}.
```

After $n$ inserted self-loops, the residual is

```math
\frac{C_n b+D_n}{65536\,4^n},
```

where both numerator sequences obey

```math
X_{n+2}=-7X_{n+1}-16X_n,
```

with

```math
C_0=-1,\quad C_1=56727,\qquad
D_0=51326,\quad D_1=849838. \qquad\text{(1)}
```

The frozen proof establishes the all-index necessary condition

```math
b\in\mathbb Z\text{ and }C_nb+D_n=0
\quad\Longrightarrow\quad C_n\in\{-1,55\}. \qquad\text{(2)}
```

For context, $C_n\equiv7\pmod8$ makes it odd and nonzero, so an
integer center base requires $`C_n\mid D_n`$. The Wronskian forces
$C_n\mid5\cdot11\cdot101$; an invariant norm excludes the factor
101, and the mod-eight residue leaves precisely the two targets.
The earlier independent validator and conceptual review certify that
reduction. The new validator also reconstructs its short algebraic
ingredients, so the implication used here is inspectable again.

## 2. A complete mod-19 orbit excludes 55

Write

```math
v_n=\binom{C_n}{C_{n+1}},\qquad
T=\begin{pmatrix}0&1\\-16&-7\end{pmatrix},\qquad
v_{n+1}=Tv_n.
```

Modulo 19, the initial state is $(18,12)^T$ and its complete orbit is

```math
\binom{18}{12}\longmapsto\binom{12}{8}
\longmapsto\binom{8}{18}\longmapsto\binom{18}{12}.
```

The closing state is exactly the starting state. Determinism therefore
makes the first-coordinate residues repeat as $18,12,8$ for every
nonnegative index. Since $55\equiv17\pmod{19}$,

```math
\boxed{C_n\ne55\quad\text{for every }n\ge0.} \qquad\text{(3)}
```

This uses the actual initial-state orbit. It does not require or claim
that $T^3=I$ on every vector modulo 19.

## 3. Modulo 17, the target -1 requires an index divisible by eight

The first-coordinate residues of the initial state orbit modulo 17
are

```math
16,15,13,9,1,2,4,8,
```

and the full pair returns after eight transitions. Only the first
entry is $-1\equiv16\pmod{17}$. Thus

```math
C_n=-1\quad\Longrightarrow\quad n=8k\text{ for some }k\ge0.
 \qquad\text{(4)}
```

This modulus also has a stronger matrix identity, obtained by exact
integer multiplication:

```math
T^8=
\begin{pmatrix}52208&26537\\-424592&-133551\end{pmatrix}
=I+17B,
```

```math
B=\begin{pmatrix}3071&1561\\-24976&-7856\end{pmatrix}. \qquad\text{(5)}
```

Let $\ell=(1,0)$ and $v_0=(-1,56727)^T$. The required first-order
coefficient is

```math
\ell Bv_0=-3071+1561\cdot56727
=88547776\equiv12\pmod{17}. \qquad\text{(6)}
```

Its nonzero residue supplies the all-index step that a finite
recurrence scan cannot supply.

## 4. An elementary matrix lifting lemma

**Lemma.** Let $p$ be an odd prime and $S=I+pB$ an integer square
matrix. Let $v$ be an integer column vector and $\ell$ an integer row
vector with $\ell Bv\not\equiv0\pmod p$. For every positive integer
$k$,

```math
v_p\!\left(\ell(S^k-I)v\right)=1+v_p(k). \qquad\text{(7)}
```

Here $v_p(a)$ for a nonzero integer $a$ is the exponent of $p$ in
its factorization. The proof below establishes that the expression
in (7) is nonzero, so no valuation of zero is taken.

**Proof.** First prove by induction on $r\ge0$ that

```math
S^{p^r}=I+p^{r+1}B_r,\qquad B_r\equiv B\pmod p. \qquad\text{(8)}
```

For $r=0$, take $B_0=B$. If (8) holds, the binomial theorem applies
to $I+p^{r+1}B_r$, since the identity commutes with $B_r$. Its first
nonconstant term in the $`p`$th power is $p^{r+2}B_r$. For
$2\le j\le p-1$, the term

```math
\binom pj p^{j(r+1)}B_r^j
```

is divisible entrywise by $p^{r+3}$, because $p\mid\binom pj$
and $1+j(r+1)\ge r+3$. The last term is also divisible by
$p^{r+3}$, since $p(r+1)\ge r+3$ for odd $p\ge3$ and $r\ge0$.
Thus (8) holds at $r+1$, with $`B_{r+1}\equiv B_r\equiv B\pmod p`$.

Now write $k=p^r u$ with $p\nmid u$. Raising (8) to the positive
integer power $u$ and reducing entrywise modulo $p^{r+2}$ gives

```math
S^k-I\equiv u p^{r+1}B_r\pmod{p^{r+2}},
```

because every term of degree at least two contains
$p^{2(r+1)}$, a multiple of $p^{r+2}$. Applying $\ell$ and $v$,

```math
\frac{\ell(S^k-I)v}{p^{r+1}}
\equiv u\ell B_rv\equiv u\ell Bv\not\equiv0\pmod p.
```

This proves exact divisibility by $p^{r+1}$ and establishes (7).
The argument requires no eigenvalue estimates, convergence assertion,
infinite computation, or invertibility over the integers. $\square$

## 5. The only occurrence of -1 is at zero

Apply the lemma with $p=17$, $S=T^8$, $B$ from (5), $v=v_0$, and
$\ell=(1,0)$. Since $`\ell v_0=C_0=-1`$,

```math
\ell(S^k-I)v_0=C_{8k}+1.
```

Equations (6)--(7) therefore prove the exact formula

```math
\boxed{v_{17}(C_{8k}+1)=1+v_{17}(k)
\quad\text{for every }k>0.} \qquad\text{(9)}
```

In particular $C_{8k}+1\ne0$ for every positive $k$. Combined with
(4), this gives

```math
\boxed{C_n=-1\quad\Longleftrightarrow\quad n=0
\quad(n\ge0).} \qquad\text{(10)}
```

Equations (2), (3), and (10) settle the complete integer-center
problem: its only index is zero, with $`b=-D_0/C_0=51326`$. For every
positive insertion count the retained center equation has no integer
base at all. Digit legality need not be checked afterward, because
even this necessary center condition fails.

## 6. Exploratory alternatives and limits

The frozen norm and Wronskian arguments produced a finite target set
but did not themselves bound the repetition count. The corresponding
norm equation can be rewritten as a quadratic norm or Pell-type
constraint; no solution of that Diophantine problem is assumed here.

An exploratory check of small complete modular periods found that
moduli 19, 61, and 109 omit the target 55, while modulus 17 has a
unique residue class for the target -1. Only the small mod-19 and
mod-17 certificates are used in the proof. The exploratory search
tested the fixed list
`3,5,7,11,13,17,19,23,25,31,37,41,49,55,61,71,73,79,89,97,101,109`,
with a 100,000-transition cap per modulus; every listed case closed
within that cap. These finite observations suggested the proof and
are not an all-index inference by themselves. The artifact retains
every period and both sets of target index residues.

One tempting shortcut would be to lift the short mod-19 initial-state
period as though it were a full matrix period. That implication is
false in general: returning one vector does not imply returning every
vector. In this very example,

```math
T^3\equiv\begin{pmatrix}17&14\\4&14\end{pmatrix}\ne I
\pmod{19},
```

even though it fixes $v_0$ modulo 19. The proof explicitly uses the stronger, verified
$T^8\equiv I\pmod{17}$ in (5), together with the nonzero coefficient
(6). Merely having a unique modular target residue is also insufficient
without the lifting step.

This settles exactly the terminal self-loop template of the shortest
base-51326 prefix. It does not exclude other inserted cycles, mixed
cycles, different prefixes, edited carries, or base-51326 Lychrel
constructions. The other templates in the frozen pumping report
retain their own statuses until a separate certificate updates them.
No mathematical novelty claim is made for the lifting lemma or its
application.

## 7. Reproducibility and independent validation

```bash
python3 scripts/certify_base51326_self_loop.py
python3 scripts/validate_base51326_self_loop.py
```

The producer binds the frozen recurrence report, its validator and
review, this document, and the new producer by SHA-256. The independent
validator imports none of those arithmetic implementations. It
reconstructs the recurrence from the original free-coordinate carry
map, verifies the target reduction, both complete modular orbits,
the exact matrix power, and the nonzero lifting coefficient. It also
checks the binomial divisibility inequalities used in the lemma.

Sixteen finite lifting controls are retained separately: four choices
of $17$-adic unit and four valuations of the index. They check the
implementation using modular matrix arithmetic, but the all-index
conclusion rests on the induction in Section 4, not on those controls.
