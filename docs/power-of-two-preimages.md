# A binomial tree for inverse steps in power-of-two bases

**English** · [简体中文](power-of-two-preimages.zh-CN.md) · [Topic index](topics.md)

## 1. An asymptotic counting theorem

Fix $b=2^m$ with $m\ge1$. There is a constructive set of ordinary
Lychrel integers of each length $9+2k$ and $10+2k$, $k\ge0$.
The two counts are the same number $N_m(k)$. At fixed $m$,
```math
N_m(k)=\Theta_m(\lambda_m^k).
```
The exact growth factor of this construction satisfies
```math
\boxed{\displaystyle\lambda_m \sim 2^m\sqrt{2m}\quad (m\to\infty).}
```
In fact $\lambda_m^2/4^m=2m+O(\log(m+1))$. Thus the lower
growth factor per variable digit pair, divided by the base, is
unbounded even for a construction with only $m+1$ additions before
joining a known family. This counts starting integers. They can
share a forward trajectory. The asymptotic equivalence concerns
this construction, not all Lychrel numbers.

For example, in base two $N_1(8)=497$ and
$\lambda_1=1+\sqrt2$. These commands give an exact count and
the 124th seed at length 26, then check its entrance.

~~~sh
python3 -B scripts/power_preimage.py 2 8 --count
python3 -B scripts/power_preimage.py 2 8 123 --even
~~~

## 2. The family and the time window

Use the words $A_{k+2}$ and $D_{k+2}$ from the
[power-of-two proof](power-of-two-family.md#2-the-complete-phase-words).
Take a strip of $k$ opposite pairs immediately inside their first
and last two digits. Keep the fixed core and ends. At time zero
they are the words $`A_2,D_2`$ with the strip inserted. For the first
$m$ additions from either word there is no overflow. At each step
the variable pairs in the **next** word have high digit zero and
low digit $n=b-1$. This follows directly from the P, H and Q words
there, including the empty P chain in binary. The first two digits
differ from the reversed final two digits throughout this window.

Both strip boundaries have low incoming carry zero and high
outgoing carry one during those $m$ additions. Indeed a sum $n$
gives low digit $n$ exactly with incoming zero, and high digit
zero exactly with incoming one, propagating the same bits.
One extra fixed neutral pair can be included to see the boundaries
even at strip length zero.

Count all possible replacements at time zero, preserving those
boundary carries and requiring final pair sums $n$ at time $m$.
The [strip argument](paired-preimages.md#1-a-window-ending-in-complementary-sums)
shows that each such word is Lychrel. The next step after the window
reaches $D_{k+2}$ or $A_{k+3}$ respectively. We now determine the
weighted graph exactly for this window. The derivation in Sections
3 and 4 only needs $2^m\mid b$.

## 3. Complementary incoming carries are forced

At one depth of a closed walk, for times $i=0,\ldots,m-1$, let
$`c_i,C_i`$ be the incoming and outgoing low carries. Write
$`H_i,h_i`$ for the incoming and outgoing high carries. The outer cut
stores $`(c_i,h_i)`$ and the next deeper cut $`(C_i,H_i)`$. Put
$`q_i=n+d_i`$ for the actual sum of opposite digits. The output sum is
$`2q_i+c_i+H_i-b(C_i+h_i)`$, giving
```math
d_{i+1}=2d_i + b(1-C_i-h_i) + c_i+H_i-1,\qquad d_m=0.
```
Unroll this recurrence modulo $2^m$. The last term contributes
```math
\sum_{i=0}^{m-1}2^{m-1-i}(c_i+H_i-1)\equiv0\pmod{2^m}.
```
Its absolute value is at most $2^m-1$. Its first nonzero signed
digit, if any, dominates all later terms. Hence
**$`H_i=1-c_i`$ at every time**.

If $d_i=0$, then $`C_i=c_i,\ h_i=H_i`$ and $d_{i+1}=0$.
Otherwise both outgoing carries equal the indicator of $`d_i>0`$.
Thus the nonzero times form an initial interval $`[0,t)`$, and
```math
d_i=b\sum_{j=i}^{t-1}(2h_j-1)2^{i-1-j}\quad(i<t).
```
Conversely every such signed sum is an integer of absolute value
strictly between zero and $b$, with sign determined by its first
term. It gives the required outgoing carries for any incoming bits.
The lifetime $t=0$ means all deviations are zero.

## 4. A tree with a carried binary word

Let $E$ be the subset of times for which $`c_i=h_i`$, and retain
the binary word $c$ of the low carries. These data recover $h$.
Write $`P_t=\{0,\ldots,t-1\}`$. The edge rule is exactly
```math
E\subseteq P_t,\qquad E'=P_t\setminus E,\qquad
c'=c\mathbin{\mathrm{xor}}E'. \qquad\text{(1)}
```
Here xor flips the bits on the specified subset. Indeed at active
times the next low bit $`C_i=h_i`$, so the new equality with
$`H_i=1-c_i`$ holds precisely off $E$. At inactive times the bits
were unequal and remain so. Conversely (1) realizes these choices
and the signs of the preceding sum give the unique input label
```math
q_0=n+b\sum_{i<t}(2c'_i-1)2^{-1-i},\qquad
w=b-|q_0-n|. \qquad\text{(2)}
```
The edge weight $w$ counts ordered digit splits. The root is
$(\varnothing,0)$. By uniqueness of the ordinary steps, closed
walks with their splits count distinct words, as in the
[general proof](paired-preimages.md#2-counting-without-duplication).
There are $4^m$ vertices and $2^m(2^{m+1}-1)$ directed edges.

Drop the carry word temporarily. For any fixed $E$ each neighbor
$E'$ is specified by a unique $t$. This undirected graph $T_m$ is
the binomial tree with a single loop at the empty set. Indeed
$T_0$ has only the loop. At stage $j$, the choice $t=j$ connects
each old vertex to a distinct new leaf containing $j-1$. In the
order of parents and their respective leaves the adjacency is
```math
T_j=\begin{pmatrix}T_{j-1}&I\\ I&0\end{pmatrix}.
```
Use $T_j$ also for the matrix. Its positive eigenvalue with a
positive eigenvector is $\rho_j$ given by
```math
\rho_0=1,\qquad \rho_j-\rho_j^{-1}=\rho_{j-1}.
```
Indeed an eigenvector $v$ for the previous matrix gives
$(v,v/\rho_j)$ for this one. Therefore
$`\rho_j^2=\rho_{j-1}^2+2-\rho_j^{-2}`$. First $\rho_j^2\ge1+j$,
then summation gives $\rho_j^2=2j+O(\log(j+1))$.

The graph with the carry word is strongly connected. A move
$\varnothing\to P_t\to\varnothing$ toggles $P_t$ in $c$.
The $m$ nonempty prefixes form a basis over the two-element field,
so all carry words at the empty set communicate in at most $2m$
steps. Every tree path lifts uniquely from each starting word by
(1) and induces a bijection on carry words. This proves connectivity
over every vertex. The root has a loop. The positive weights and
Perron-Frobenius theorem now give the asserted $\Theta_m$ growth
with $\lambda_m$ the spectral radius of the weighted graph.

## 5. Matching the leading constant

Every edge has weight at most $b$. Forgetting $c$ in a walk from a
fixed vertex loses no path information, so $`\lambda_m\le b\rho_m`$.
For $2\le s\le m$ we also have
```math
\lambda_m\ \ge\ b(1-2^{1-s})\,\rho_{m-s+1}.
```

Start at the empty set with a carry word whose first $s$ bits are
zero followed by $s-1$ ones. This costs at most $2m$ initial moves.
Allow only $t=0$ and $s\le t\le m$. The first $s$ times are either
all in $E$ or all absent. Contracting them to one time gives exactly
the tree $T_{m-s+1}$ with its loop. By (1) the first $s$ bits of $c$
are either preserved or all flipped at each move. Therefore for
$t\ge s$ the absolute signed sum in (2) is at most $2^{1-s}$.
The first $s$ terms have absolute sum after cancellation $2^{-s}$,
and the tail contributes at most another $2^{-s}$. The loop has
weight $b$.

Lift all closed walks at the empty set of this smaller tree. The
terminal carry word may depend on the walk. Correct it in at most
$2m$ moves, padding with the root loop to a common length. The
initial and final adjustments cost only a bounded number of steps
at fixed $m$, and the distinct middle walks stay distinct. This
proves the lower bound. Take $s=\lceil\log_2 m\rceil+1$ for large
$m$ and apply the estimate for $\rho_j$ to obtain the theorem.

## 6. Arithmetic controls

The [implementation](../lychrelf/neutral_tree.py) encodes time zero
by bit zero. It counts paths backwards and uses the counts to
select the seed of any given index without searching for its entrance.
The following enclosures are for this $m$-step graph only. Longer
windows with overflows can improve the lower bounds, as in the
[nine-base table](paired-preimages.md). A [fixed block of eight pairs](power-roots.md) also preserves the growth rate while excluding all earlier ancestors for $m\ge2$.

| $b$ | Lower endpoint for $\lambda_m$ | Upper endpoint |
| ---: | ---: | ---: |
| 2 | 2.41421 | 2.41422 |
| 4 | 5.86436 | 5.86437 |
| 8 | 14.12237 | 14.12238 |
| 16 | 33.03021 | 33.03022 |
| 32 | 75.30591 | 75.30592 |
| 64 | 168.31501 | 168.31502 |
| 128 | 370.42347 | 370.42348 |
| 256 | 805.32904 | 805.32905 |

For $m=1$ the two empty-set vertices have loops of weight $b$.
Each has an edge of weight $b/2$ to a singleton vertex, which in
turn has an edge of weight $b/2$ to the opposite empty-set vertex.
The positive eigenvalue satisfies $\lambda^2=b\lambda+b^2/4$.
This gives the exact binary value above.

This same graph has an [exact cut-rank formula and triangle
restrictions](atg-carry-cuts.md) for the membership table.

The [verifier](../scripts/verify_neutral_tree.py) solves the original
pair equations backwards for every vertex through $m=7$ with both
$b=2^m$ and $b=3\cdot2^m$. The 86,868 edges match the tree rule.
The latter bases test divisibility alone and need no assumption of
an actual Lychrel family. For each spectral interval the verifier
finds a positive integer vector $w$ and checks both inequalities
$\ell w\le Aw\le u w$ in exact arithmetic. It also checks 8,728
individual seeds by direct addition, both length parities and every
index in the recorded ranges, comparing with the
[report](../results/neutral_tree.json).

~~~sh
python3 -B scripts/verify_neutral_tree.py
~~~
