# Finite defects terminate the explicit quaternary buffer family

## Result and scope

Every finite compressed plateau seed

```text
V_k = (001)^k 2 (312)^k, width 6k+1, k>=1,
```

eventually exits the last-digit-one plateau in base four. Digits here are
most significant first; leading zeros and the stated width are retained.
Write L(k) for the number of successful compressed plateau maps. The
frozen [stationary-buffer theorem](stationary-plateau-buffers.md) supplies
the lower bound, and the new finite-defect argument supplies the upper:

\[
\boxed{3k\le L(k)\le9k-10\quad(k\ge7).}                 \tag{1}
\]

The six smaller seeds have exact lifetimes `12,19,26,33,39,46`.
Thus this family has unbounded finite lifetimes, but no member waits
forever on its plateau. We do not prove an exact formula for L(k), or
termination of every finite quaternary plateau.

The compressed map is

\[
H=V+R_m(V)+1,
\qquad P(V)=H+R_m(H)\text{ at width }m+1,
\qquad H<4^m.                                          \tag{2}
\]

Its [core interpretation](one-digit-plateaus.md) is the raw core map on
`W=4V+1` while its last digit remains one. Exiting P changes that digit;
it is neither palindrome detection nor necessarily failure of the raw
core architecture. No ordinary Lychrel existence result follows.

## 1. Radial words and the carry relation

The radial word records opposite digit sums from the outside inward.
Every sum is in `0,...,6`. An odd center is included as twice its digit;
an empty center contributes no symbol. Individual digit splits do not
affect either addition in (2). Let `S=(2,1,4)` and call p the exact number
of initial disjoint pairs agreeing with the infinite repetition of S.
A center is never counted as a disjoint pair.

We reuse the complete, independently audited five-coordinate carry
relation from the stationary-buffer proof. State `(c,d,e,f,h)` retains
low incoming and high outgoing carries for the first and second sums,
and the pending high output digit h. The actual roots are

```text
(1,0,0,0,0), (1,0,0,1,1).
```

For input pair sum s and inward high carries d',f', the equations are

\[
\begin{aligned}
c',u&=\operatorname{divmod}(s+c,4),&v&=s+d'-4d,\\
e',a&=\operatorname{divmod}(u+v+e,4),&z&=u+v+f'-4f.
\end{aligned}                                         \tag{3}
\]

All four displayed digits must be in `0,...,3`. The emitted radial sum
is `a+h`, and the next state is `(c',d',e',f',z)`. Retaining h is essential:
the second addition increases the width by one, shifting the high side.

Every actual finite addition gives a path in this relation. Allowing
every terminal carry state adds possible paths by dropping the center
constraints; it cannot remove an actual one. We use that relaxation only
to prove universal restrictions and upper bounds. We never infer a
finite arithmetic realization from a relaxed path.

## 2. Exact periodic boundary profiles and radial padding

After p input pairs from S, retain the set of

```text
(five-coordinate carry state, last emitted radial sum).
```

Every earlier emitted sum is forced to equal the corresponding symbol
of S. The last sum is retained because it can differ and thereby move
the first defect one pair outward. Keeping just the carry state would
not establish the claimed location of the output defect.

The complete initial profiles are:

| p modulo 3, represented by p | State and last emitted sum |
| --- | --- |
| 1 | `(0,0,1,0,1):2`, `(0,0,1,1,2):2`, `(0,1,1,0,2):3`, `(0,1,1,1,3):3` |
| 2 | `(0,0,0,0,2):4`, `(0,0,0,1,3):4`, `(0,1,1,0,3):1`, `(0,1,1,1,0):2` |
| 3 | `(1,0,0,0,0):4`, `(1,0,0,1,1):4`, `(1,1,0,0,1):5`, `(1,1,0,1,2):5` |

Applying the next three prescribed symbols reproduces exactly the same
profiles at p=4,5,6. This is a closed finite transition calculation,
not an extrapolation from six numerical words: the profile records the
entire carry relation needed for every next symbol. Induction therefore
makes it periodic for every positive p. In particular, p=1,2,3 have the
same residual relation as representatives `R=6+(p mod 3)`.

This also proves an exact identity on complete finite radial words:

\[
\boxed{P(SR)=S\,P(R)}                                  \tag{4}
\]

provided R has at least one disjoint pair and its first sum is two.
Prefixing S adds six physical digits. Both maps are defined because an
outer sum two forces the first addition's terminal carry to zero,
regardless of the finite interior. At the first pair of R, the profiles
at depths one and four are equal. The longer input has emitted three
extra correct sums S and retains precisely the same carry state and
last emitted sum as the shorter input. Every remaining input pair and
finite center therefore has the same residual equations.

The physical width difference is even, so the center parity also agrees.
For an even center the coincident incoming carries must agree; for an
odd center the same central digit and incoming carries give the same
column sum. The pending high output digit agrees as part of the state.
Thus matching boundary relations remain equal after imposing the exact
center constraints, proving (4) for the whole finite outputs. The
first-sum-two hypothesis is explicit; no unrestricted equality of
partial-map domains is asserted.

## 3. A finite invariant for the first defect

For p>=1, let j=p modulo three and retain the next four actual pair sums
D. Its first symbol differs from `S_j`. Start the defect analysis at

```text
(j,D) = (0,3311).
```

For each state, feed `R=6+j` stationary pairs followed by D into (3),
starting at both actual roots. Keep every path, including every inner
carry choice and every output, without a center acceptance restriction.
For each emitted word let r be the position of its first mismatch with S.
In the complete reachable graph every such output satisfies

```text
R-r in {0,1}.
next state = (r modulo 3, output[r:r+4]).
```

The periodic profiles in Section 2 justify this representative for every
actual p>=1, including p=1,2,3. Removing or adding multiples of three
stationary pairs leaves the residual state and the last emitted sum
unchanged, so it changes both mismatch positions by the same amount.
The output decrease `R-r` is exactly the actual decrease `p-p'`.
The independent validator also recomputes all transitions with the small
representatives p=1,2,3, as a control on this alignment.

The complete invariant has:

| Object | Count |
| --- | ---: |
| Defect states | 199 |
| All labeled transitions | 362 |
| Transitions leaving p unchanged | 196 |
| States at phases 0,1,2 | 60,90,49 |
| Maximum path consisting only of zero decreases | 2 |

Every transition decreases p by zero or one; none increases it. The
zero-decrease subgraph is acyclic. The certificate stores each vertex's
exact longest remaining path length, and the independent checker derives
those ranks by removing sinks. Hence at most two zero decreases occur
before a decrease: any three successful maps while p stays positive
include at least one decrease.

Four known output defect pairs are always available. When r=R, the
retained prefix supplies exactly four; when r=R-1, it supplies five and
we retain the first four. No guessed new input symbol supplies missing
information. All reachable states and edges are saved, not only a
selected favorable orbit through the graph.

## 4. The actual exterior boundary at p=0

The preceding graph applies to a defect behind a positive stationary
prefix. When p reaches zero, its interior boundary relation must be
replaced by the two actual roots of (3).

Take all 60 phase-zero defect prefixes from the invariant as starting
words, feed their four symbols from the actual roots, and retain every
possible four-symbol output. This complete graph has **60 states and
52 edges**. It is acyclic, with maximum path length **one**. Therefore
at most one additional plateau map can succeed after p reaches zero.
An empty outgoing relation means that no actual defined P map can have
that input prefix; it does not mean ordinary reverse-and-add is undefined.

For a positive initial p, at most `3p` successful maps reach p=0: there
can be at most two zero decreases before each of its p unit decreases.
The actual-root graph then adds at most one. Thus

\[
\text{remaining successful plateau maps}\le3p+1.        \tag{5}
\]

This includes an unfinished final block: a path stopping before its next
decrease contributes at most two maps, already covered by its allocated
three-map block. At p=0 initially, (5) reduces to the separately checked
one-map bound. The final extra map must not be omitted.

## 5. Initializing every member of the explicit family

The radial word of V_k is `S^k` followed by the odd-center sum four.
One exact finite computation on V_7 proves that:

* its first 52 plateau maps succeed;
* every source before map 52 has outer sum two;
* at time 52 the width is 95 and its radial prefix is `3311`.

The certificate retains all 53 complete radial states. Its independent
checker starts from the literal base-four integer and performs both
fixed-width additions directly, comparing every radial digit including
each finite center.

For every k>=7, equation (4) transports this entire computation through
the extra `S^(k-7)` prefix. At time 52 the state therefore has exactly

\[
p=3k-21,\qquad m=6k+53,\qquad D=3311.                  \tag{6}
\]

The first defect is exact because 3 differs from the next expected sum 2.
The four retained defect pairs are safely separated from the center:

\[
m-2p=95\ge8.                                          \tag{7}
\]

After a map with decrease a in `{0,1}`, m grows by one and p decreases
by a. Hence `m-2p` increases by `1+2a`; it never becomes smaller than
95. The four defect pairs remain disjoint for the whole induction,
including p=0. This supplies the finite-width hypothesis that a purely
formal radial boundary argument would otherwise lack.

Combining (5) and (6) gives

\[
L(k)\le52+3(3k-21)+1=9k-10,
\]

which proves (1). The complete finite checks for k=1,...,6 finish the
family theorem. No bounded search over k is substituted for this
all-parameter initialization and decreasing integer p.

## 6. Failed fits and unnecessary larger contexts

The first eight exact lifetimes are

```text
k:     1  2  3  4  5  6  7  8
L(k): 12 19 26 33 39 46 53 59.
```

The early fit `7k+5` fails at k=5. Later observed repeated front shapes
and apparent increments of twenty for three additional input blocks do
not establish an exact lifetime formula. The proof uses the complete
199-state necessary invariant and a conservative upper bound instead.

Exploratory defect contexts of five and six pairs completed with 463 and
977 states. Contexts of lengths 7,8,9,10,12,14 reached the unchanged
1,000-state cap and remain incomplete. None supplies a proof dependency
or an exclusion. Four pairs already give the complete invariant used
here. The boundary-path cap remains 20,000; neither completed proof
graph hits a cap.

These results classify the explicit family and the stated defect class.
They leave arbitrary finite quaternary plateaus open. In particular, a
local stationary carry loop without a reachable actual root or a finite
center is not an infinite finite-seed certificate.

## 7. Independent validation and preservation

The new validator imports no new producer arithmetic. It independently
enumerates all four carry bits in (3), reconstructs every boundary
profile and graph edge, checks complete reachability, and recomputes the
two acyclic ranks by a different algorithm. Direct integer arithmetic
replays the initialization, all eight finite lifetimes, and 2,000 radial
padding controls with arbitrary opposite sums and both center parities.
The controls supplement the all-width carry proof.

Focused mutation tests reject omitted edges, altered decreases, false
ranks, a corrupted last-output profile, finite-center corruption, an
invalid width margin, omission of the final map in (5), and stronger
unsupported lifetime or general-termination claims.

The package preserves all 1040 non-overview predecessor bindings, pinned
by `results/even_core_checkpoint_verification.json` at SHA-256
`f0aba0f28fafe3c203de7f72b7cd9360e683ca54aa65e53a78fcb56862ec18e5`.
Only new files are added.

```sh
python3 scripts/certify_quaternary_buffer_fronts.py
python3 scripts/validate_quaternary_buffer_fronts.py
python3 -m unittest tests.test_quaternary_buffer_fronts -v
```

Artifacts:
[certificate](../results/quaternary_buffer_fronts_certificate.json.gz),
[independent validation](../results/quaternary_buffer_fronts_validation.json),
[implementation](../lychrelf/quaternary_buffer_fronts.py).
