# A two-successor recurrence for palindromic exact-return cores

**English** · [简体中文](palindromic-core-recurrence.zh-CN.md) · [Topic index](topics.md)

Every admissible palindromic folded state has at most two inward
successors in every even base. This is an all-width local theorem,
with explicit formulas and exact digit bounds; it is not an all-width
classification of the bases admitting palindromic cores.

The result gives a smaller transition mechanism than the 64 carry
assignments used by the earlier
[palindromic core classifier](irreducible-palindromic-core-bases.md).
Two different kinds of branching are possible, but they cannot occur
at the same step. A separate counterexample below explains why simply
forgetting the two digit coordinates does not yield an exact finite
carry-only model. No novelty claim is made.

## 1. State and exact equations

Let the base $b\ge2$ be even, write $M=b-1$, and use the folded state

```math
S=(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R).
```

Here $`p,t\in\{0,\ldots,M\}`$ are digits and every other entry is a bit.
Assume $`(h_L,h_R)`$ is either $(1,0)$ or $(0,1)$. This includes every
state reachable under the palindrome restriction from a valid outer
boundary. The theorem also covers arbitrary states satisfying these
conditions, whether reachable or not.

The [folded core equations](core-return-automaton.md) recognize

```math
F_{\ell+1}(F_\ell(W))=M W 0,
```

where all words retain their fixed widths and every intermediate word
must fit its prescribed width. In a palindromic transition, the next
high core digit equals the previous low digit $p$. The two final carry
bits therefore swap:

```math
h'_L=h_R,\qquad h'_R=h_L.
```

Writing $x$ for the next low core digit, the remaining column equations
are exactly

```math
\begin{aligned}
z_L&=x+p+c_L-bc'_L,&
z_R&=x+p+c'_R-bc_R,\\
f_L&=z_L+z_R+d_L-bd'_L,&
f_R&=z_L+z_R+d'_R-bd_R,\\
y_L&=f_L+t+e_L-be'_L,&
y_R&=f_L+t+e'_R-be_R,\\
y_L+y_R&=p-h_L+bh_R.
\end{aligned} \qquad\text{(1)}
```

Every $`x,z_L,z_R,f_L,f_R,y_L,y_R`$ must be a digit. The successor is

```math
S'=(x,f_R,c'_L,c'_R,d'_L,d'_R,e'_L,e'_R,h_R,h_L). \qquad\text{(2)}
```

The unequal $h$ pair persists. Even-center acceptance requires equality
of these two carries, so it remains impossible.

## 2. A digit-difference lemma

Suppose $a,a'$ are digits and

```math
a-a'=u-v-b(r-s)
```

with $u,v,r,s$ bits. If $r\ne s$, the digit-difference bound
$-M\le a-a'\le M$ forces one of the following two cases:

| $(r,s)$ | $(u,v)$ | $(a,a')$ |
| --- | --- | --- |
| $(1,0)$ | $(1,0)$ | $(0,M)$ |
| $(0,1)$ | $(0,1)$ | $(M,0)$ |

For example, when $(r,s)=(1,0)$, the right side is at most $1-b=-M$;
equality is the only legal value. Consequently

```math
r\ne s\quad\Longrightarrow\quad a+a'=M. \qquad\text{(3)}
```

This simple boundary fact will eliminate almost all carry choices.

## 3. The final addition fixes both new e carries

Set

```math
Y=p-h_L+bh_R.
```

For $`(h_L,h_R)=(1,0)`$, the legal range is $0\le Y\le b-2$;
$p=0$ has no successor. For $`(h_L,h_R)=(0,1)`$, the legal range is
$b\le Y\le2b-2$; $p=M$ has no successor. In particular,

```math
Y\ne M. \qquad\text{(4)}
```

Subtract the two $y$ equations in (1):

```math
y_L-y_R=e_L-e'_R-b(e'_L-e_R).
```

By (3) and (4), $`e'_L\ne e_R`$ is impossible. Hence

```math
\boxed{
e'_L=e_R,\qquad
e'_R=(Y-e_L)\bmod2,\qquad
f_L=\frac{Y-e_L-e'_R}{2}+be_R-t.
} \qquad\text{(5)}
```

The residue in (5) is the representative in $`\{0,1\}`$. Thus both
carries and $f_L$ are unique. If $f_L$ is not a digit, no edge exists.
Reconstructing $`y_L,y_R`$ and checking their digit bounds retains exact
equivalence with (1); the implementation performs these checks explicitly.

## 4. The new d-left carry and the intermediate sum are unique

Let

```math
u=f_L-d_L\in[-1,M],\qquad Z=z_L+z_R=u+bd'_L.
```

The conditions $0\le Z\le2M$ and $`0\le Z+d'_R-bd_R\le M`$
force

```math
\boxed{
d'_L=
\begin{cases}
1,&u=-1,\\
0,&u=M,\\
d_R,&0\le u\le b-2.
\end{cases}
} \qquad\text{(6)}
```

For $u=-1$, choosing zero would make $Z$ negative. For $u=M$,
choosing one would make $`Z=2b-1>2M`$. In the remaining interval,
choosing $`d'_L\ne d_R`$ shifts $`f_R=u+b(d'_L-d_R)+d'_R`$
outside the digit range for either value of $d'_R$.

Thus $Z$ is fixed. If $Z=M$, the right $f$ digit is
$`M+d'_R-bd_R`$, and its digit bound forces

```math
\boxed{d'_R=d_R\quad\text{when }Z=M.} \qquad\text{(7)}
```

If $Z\ne M$, test the two possibilities $`d'_R\in\{0,1\}`$;
each is retained exactly when $`f_R=Z+d'_R-bd_R`$ is a digit.
The boundary $Z=M$ occurs precisely when
$`(f_L,d_L)=(0,1)`$ or $(M,0)$.

## 5. The first addition has only one possible boundary exception

Adding the $z$ equations gives

```math
Z=2(x+p)+c_L+c'_R-b(c'_L+c_R).
```

Because $b$ is even, parity forces

```math
\boxed{c'_R=(Z-c_L)\bmod2.} \qquad\text{(8)}
```

Subtracting them gives

```math
z_L-z_R=c_L-c'_R-b(c'_L-c_R).
```

The digit-difference lemma shows that $`c'_L=c_R`$ unless $Z=M$.
At $Z=M$, the ordinary candidate $`c'_L=c_R`$ is still tested.
There can also be the candidate $`c'_L=1-c_R`$, but it is possible
only when $`c_L\ne c_R`$. More explicitly:

| Old $`(c_L,c_R)`$ | Exceptional new $`(c'_L,c'_R)`$ | $`(z_L,z_R)`$ |
| --- | --- | --- |
| $(1,0)$ | $(1,0)$ | $(0,M)$ |
| $(0,1)$ | $(0,1)$ | $(M,0)$ |

These are all the exceptions: at $Z=M$, (8) gives
$`c'_R=1-c_L`$ because $M$ is odd, and (3) fixes the remaining bits.
For each candidate $c'_L$, recover

```math
\boxed{x=\frac{Z-c_L-c'_R+b(c'_L+c_R)}2-p.} \qquad\text{(9)}
```

The numerator is even by (8). Retain the candidate exactly when
$`x,z_L,z_R`$ are digits.

## 6. The two-successor theorem and the two branching types

Equations (5)--(9), followed by the stated digit bounds, are necessary
for every legal edge. Conversely, substituting their reconstructed
digits and carries into (1) verifies every column equation. Hence the
recurrence is both sound and complete.

There are only two cases:

1. **Ordinary case, $Z\ne M$.** The carries $`c'_L,c'_R,d'_L,e'_L,e'_R`$
   and digit $x$ are fixed. Only $d'_R$ can branch into two choices.
   If both survive, their next $t$ digits differ by one, and all other
   coordinates except $d'_R$ agree.
2. **Boundary case, $Z=M$.** The carry $d'_R$ is fixed by (7).
   Only $c'_L$ can branch into two choices. If both survive, their next
   $p$ digits differ by $b/2$, and all other coordinates except $c'_L$
   agree.

Therefore

```math
\boxed{\#\{\text{legal palindromic successors of }S\}\le2.}
```

In particular, if $1\le f_L\le b-2$, the boundary case is absent and

```math
c'_L=c_R,\qquad d'_L=d_R,\qquad e'_L=e_R.
```

These are three forced carry shifts. The theorem applies uniformly at
arbitrary core width and every even base. The separate outer-boundary
theorem further restricts actual exact-return cores to $b\equiv2\pmod4$;
that extra restriction was not needed here.

## 7. Why a carry-only quotient does not close the problem

A natural attempted simplification was to retain the eight carry bits
and forget $p,t$. This already loses exact successor existence in base
two. The following is a valid reachable palindrome-restricted path:

```text
(1,0, 1,0,0,0,1,1,1,0)
  -> (0,1, 1,0,0,0,1,1,0,1)
  -> (1,1, 1,0,0,0,1,1,1,0).
```

The first state is an outer-boundary initial state and has one legal
successor. The last state has none. Their eight carry bits are identical;
only $t$ differs. Thus the direct projection onto carry bits is not an
exact quotient of this transition system, even at a single fixed base.
The validator saves and independently checks this counterexample.

This obstruction concerns the direct projection only. It does not rule
out a stronger invariant retaining transformed digit coordinates,
additional memory, or exact arithmetic domains. Likewise, a bound of
two successors does not prove that paths terminate or that only
$2,50,1286$ admit palindromic cores at arbitrary width.

## 8. Independent checks and complete graphs in selected bases

The [recurrence](../scripts/palindromic_core_recurrence.py) is checked
against the existing independent solver, which enumerates all 256
next-carry assignments and is then filtered by the actual digit equality
$\text{high}=p$. It does not assume the new recurrence formulas.

For each of bases $2,4,6,8,10$, the comparison covers every admissible
state, including states not reachable from the outer boundary:

| Base | All states checked | No successors | One successor | Two successors |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 512 | 432 | 32 | 48 |
| 4 | 2,048 | 1,616 | 96 | 336 |
| 6 | 4,608 | 3,568 | 160 | 880 |
| 8 | 8,192 | 6,288 | 224 | 1,680 |
| 10 | 12,800 | 9,776 | 288 | 2,736 |

There are 28,160 state comparisons and 12,160 matching legal edges.
The artifact includes an explicit two-successor example of each branching
type, including the smallest base where boundary behavior matters.

The validator additionally constructs the complete restricted reachable
graphs for the 53 explicitly listed bases

```math
\{2,6,10,\ldots,198\}\cup\{482,1286,34706\}.
```

All 975 states and 764 edges agree with the independent solver.
Each of these particular graphs is acyclic, as verified by a complete
topological pass. Counting all accepting paths therefore gives an
all-width result **within these selected bases**: base two has exactly
one accepted palindromic core, at width three; bases 50 and 1286 each
have exactly one, at width seven; the other 50 bases have none.
These are the already known witnesses. This is distinct from the earlier
all-base, width-at-most-21 classification: the two statements bound
different variables. Universal acyclicity has not been proved.

The [validation script](../scripts/validate_palindromic_core_recurrence.py)
writes the [full result record](../results/palindromic_core_recurrence_validation.json):

```bash
python3 scripts/validate_palindromic_core_recurrence.py
```

The small-base checks audit the implementation; the unrestricted local
branching theorem follows from the digit bounds and equations above.
No new accepting base or Lychrel construction is claimed.
