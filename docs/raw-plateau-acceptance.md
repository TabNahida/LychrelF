# Acceptance-aware pruning of raw plateau image prefixes

**English** · [简体中文](raw-plateau-acceptance.zh-CN.md) · [Topic index](topics.md)

## 1. What changes

The previous base-1634 theorem bounded the first noncritical inner carry
decision by depth 13 in a stable-boundary word with six consecutive raw
plateau predecessors. Its prefix graph contained branches that could
not complete to an accepted word. A sound recursive test now removes
some of those branches while preserving the recognized language exactly.

The resulting complete certificates prove:

| Base | Consecutive raw predecessors | States | Edges | Longest critical path | First noncritical depth bound |
| --- | --- | --- | --- | --- | --- |
| 14 | 6 | 144 | 142 | 17 | 18 |
| 1634 | 6 | 52 | 50 | 9 | 10 |
| 1634 | 11 | 42 | 40 | 7 | 8 |

All three statements require compressed endpoints $(b-4,1)$. The
depth bounds apply when a noncritical inner sum exists. An entirely
critical interior has carry zero and compressed width at most 22 in
the base-1634 six-image class, or at most 18 in the eleven-image class.
These are uniform statements over all widths, obtained from complete
finite graphs. The improved base-1634 bound is **10 for six predecessors**
and **8 for eleven predecessors**; the assumptions must not be conflated.

The pruning is a sufficient test for an empty continuation language.
A state that survives is not asserted to have any accepted completion.
Consequently these graphs still need not be fully trimmed. The observed
depth-two bound on the saved trajectory remains unproved, and no accepted
six-image counterexample with a deeper decision was found in the bounded
completion experiments described below.

The existing 8190-map orbit cap was not increased. No trajectory maps
were recomputed or added for this checkpoint. Earlier source files,
certificates, and proof documents remain unchanged.

## 2. Definitions inherited from the raw image theorem

Assume $b\ge3$ and retain all fixed-width leading zeros. The raw map is

```math
Z=W+bR_n(W)+b-1-b^n,\qquad
F_b(W)=Z+R_{n+1}(Z)+1,\qquad\text{(1)}
```

with both intermediate values required to fit width $n+1$. Let
$\mathcal P_0$ be all nonempty words ending in one, and let

```math
\mathcal P_{d+1}=\{F_b(W):W\in\mathcal P_d,
                                  \ F_b(W)\equiv1\pmod b\}.\qquad\text{(2)}
```

No padding is inserted or removed. Each predecessor has exactly one
fewer digit. The exact folded recognizers for these languages and their
center conditions were derived in
[Raw plateau carry depth](raw-plateau-carry-depth.md).

For depth $d\ge2$, an interior recognizer state is

```math
q=(\alpha,\beta,S),\qquad\text{(3)}
```

where $\alpha,\beta$ are the common second-addition carries and $S$
is a finite subset of raw sources. Each noninitial source has the form

```math
r=(x,a,c,p).\qquad\text{(4)}
```

Here $x$ is a delayed low digit of the predecessor, $a,c$ are the
first-addition carries, and $p$ is a folded state in the depth-$`(d-1)`$
predecessor language. The opposite predecessor pair has not yet been
completed: its low digit $x$ must eventually be consumed.

The value `None` is a distinct initial sentinel. It is not an empty
language marker. The new implementation uses the separate value
`DEAD = False` for a state proved to have no accepted continuation.

Let $\mathcal C_d(q)$ denote the set of all finite remaining center
words accepted after state $q$. It includes either parity: a remaining
word can be empty, a single digit, or an outer pair surrounding another
remaining word. This definition refers to the exact residual language;
it does not assume any bounded completion length.

## 3. The delayed-digit obligation

Consider any accepted completion that uses source (4). The predecessor
has an unconsumed low digit $x$. Exactly one of the following must hold:

1. The predecessor's remaining word is the single center digit $x$.
   Its recognizer must accept `center(x, p)`.
2. The predecessor's remaining word starts with an opposite pair
   $(x,y)$ for some legal high digit $y$. Its recognizer must have a
   nonrejecting transition

   $$p'=\mathrm{step}_{d-1}(x,y,p),\qquad\text{(5)}$$

   and $\mathcal C_{d-1}(p')$ must be nonempty.

This is a necessary condition independent of how many output pairs are
still unread. It follows from the meaning of the delayed digit, not
from a statistical observation about accepted examples.

The center parities deserve explicit attention. At an empty output
center, the raw transducer requires equal first carries and predecessor
acceptance of the single digit $x$, giving case 1. At a digit output
center, it finishes a predecessor pair $(x,y)$ and requires predecessor
empty-center acceptance, giving case 2. If the output instead has
another pair, the next transition also finishes $(x,y)$ before the
remaining predecessor word is processed, again giving case 2. Thus no
short or opposite-parity completion escapes the condition.

The possible highs in case 2 form a complete small set. If $p$ is an
interior state with outer second carries $(u,v)$, enumerate the two
new carry bits $`U,V\in\{0,1\}`$ and keep legal digits satisfying

```math
y=x-u-bv+V+bU,\qquad
0\le x-u+bU\le2b-2.\qquad\text{(6)}
```

At the predecessor's initial sentinel, the complete set is $(0,1)$
when $x=1$, and empty otherwise. The exact lower-depth transition
filters these possible highs further. No high digit or carry choice
is sampled during pruning.

## 4. A finite, language-preserving recursion

Define the reduction $T_d(q)$ as follows.

* Leave the initial sentinel unchanged. Leave every depth-one state
  unchanged. No coaccessibility assumption about these states is needed.
* At depth $d\ge2$, process each raw source in (3). Retain an initial
  raw source `None` unchanged.
* For a source (4), first replace its child by

  $$\bar p=T_{d-1}(p).\qquad\text{(7)}$$

  If this is `DEAD`, discard the source.
* Otherwise retain the source, with $p$ replaced by $\bar p$, if
  `center(x, p_bar)` accepts, or if some high from (6) gives a
  nonrejecting lower transition $p'$ with

  $$T_{d-1}(p')\ne\mathrm{DEAD}.\qquad\text{(8)}$$

  Discard it if neither alternative holds.
* Retain the same outer carries. If no raw sources remain, return
  `DEAD`; otherwise return the state with the retained subset.

Every recursive query in (7) or (8) has smaller predecessor depth.
The branching is finite: each state contains a finite subset, and each
delayed digit has at most two legal matching highs. The procedure
therefore terminates for every finite state without a word-length
bound or an assumed termination property of an orbit.

**Reduction theorem.** If $T_d(q)=\mathrm{DEAD}$, then
$\mathcal C_d(q)=\varnothing$. Otherwise

```math
\mathcal C_d(T_d(q))=\mathcal C_d(q).\qquad\text{(9)}
```

Proof is by induction on $d$. The unchanged base and initial states
give equality immediately. For a noninitial higher-depth source,
the induction hypothesis says that replacing $p$ by $\bar p$ preserves
exactly the same remaining predecessor words. All upper transducer
digit and carry equations are unchanged, so this replacement neither
creates nor removes an output completion.

If the source is discarded, case 1 of Section 3 fails, and every legal
case-2 transition either rejects or leads to a lower state proved empty
by the induction hypothesis. Therefore that source contributed no
accepted output completion. A state's language is the union over its
raw sources, so removing these empty contributions preserves the union.
An empty retained subset proves the entire residual language empty.
This proves (9).

The converse is not used and is not established: a non-`DEAD` state may
still have an empty residual language. In particular, (8) treats a
surviving lower state as merely not yet proved empty, rather than as
coaccessible. This distinction is essential to the soundness and scope
of the result.

The production wrapper applies $T_d$ after every folded transition.
By (9), it recognizes exactly $\mathcal P_d$. Its ordinary center
predicate can be reused on the reduced states. The recursive pruning
does not replace the center conditions with a heuristic.

## 5. Complete critical graphs and the new bounds

Write $W=bV+1$, with $`|V|=m`$, and suppose the compressed endpoints are
$`(v_0,v_{m-1})=(b-4,1)`$. The first two folded pairs of $W$ are

```math
(1,1),\qquad (b-4,h),\quad h\in\{b-4,b-3\}.\qquad\text{(10)}
```

The graph state remains $(h,q)$, where $q$ now includes the sound
reduction. Every critical edge reads

```math
l=b-1-h\qquad\text{(11)}
```

and every legal matching high, then applies the exact transition and
reduction. It enforces the next compressed radial sum
$`s_i=v_i+v_{m-1-i}=b-1`$. After the two initial pairs, a path of $L$
edges imposes precisely $`s_1,\ldots,s_L=b-1`$.

Because pruning preserves the full language, every accepted stable
word still follows this graph until its first noncritical sum or
center. Complete breadth-first exploration, independent reconstruction
of all outgoing edges, and acyclicity therefore give the same
all-width implication as before: longest critical path $L$ implies
first noncritical depth at most $L+1$.

The center cases remain unchanged. For odd width $`|W|=2a+1`$, the last
compressed radial sum is the output center digit plus the last high
digit, at depth $a-1$ after $a-2$ graph edges. For even width $`|W|=2a`$,
the last compressed radial sum is twice the last high digit, with the
same depth convention. In an even base, that doubled center cannot
equal the odd critical value $b-1$.

An entirely critical interior has no first noncritical depth. Its
drive is zero because the outer sum $s_0=b-3$ kills the initial carry.
It can only have even compressed width, with

```math
m\le2L+4.\qquad\text{(12)}
```

Consequently the six-image base-1634 graph, with $L=9$, proves depth
10 and all-critical width at most 22. The eleven-image graph, with
$L=7$, proves depth 8 and all-critical width at most 18.

Each saved graph completed under a 50,000-state cap and 30-second
time cap. These caps are checked between complete state expansions;
a single expansion can overshoot either cap. An incomplete graph
does not certify a longest path or a carry-depth theorem.

## 6. Relation to the actual orbit

The explicit fixed-width identity $F_b(01)=021$ gives an additional
raw predecessor before the `021` seed. If $W_t$ is the input state
at step $t$ of a continuing last-one `021` prefix, then

```math
W_t\in\mathcal P_{t+1}.\qquad\text{(13)}
```

Thus the six-image theorem applies for $t\ge5$ and the eleven-image
theorem for $t\ge10$, whenever the compressed endpoints are $(1630,1)$.
The previously validated base-1634 prefix contains 4546 such stable
inputs, with the earliest at $t=543$. Both implications cover all of
them. The same conditional implication covers any future continuing
state with those endpoints; it does not assert that such future states
exist or that continuation is infinite.

The observed carry depth at most two remains stronger than either
proved bound. The theorem also does not give a closed transition law
for the truncated radial window: computing the next window may still
require information not retained in the current window.

## 7. Reproduction and audit artifacts

Run:

```sh
python3 scripts/probe_raw_plateau_acceptance.py
python3 scripts/validate_raw_plateau_acceptance.py
python3 -m unittest discover -s tests -p 'test_raw_plateau_acceptance*.py'
```

The new implementation is
[`raw_plateau_acceptance.py`](../lychrelf/raw_plateau_acceptance.py).
The generator writes the
[`summary`](../results/raw_plateau_acceptance.json) and
[`complete graph certificates`](../results/raw_plateau_acceptance_certificates.json.gz).
They use the existing topological interned tuple/frozenset encoding,
without modifying the earlier certificate. Every graph state and
outgoing edge is preserved. The three graphs share 7832 interned
objects; the compressed certificate is approximately 40 KB.

The six-image reductions required 8810 distinct recursive queries in
base 14 and 3978 in base 1634. They proved 541 and 310 queried residual
states empty, respectively. The eleven-image base-1634 reduction used
120,025 queries and proved 12,461 queried states empty. These internal
query counts measure the pruning computation, not accepted words or
reachable orbit states.

The [independent validator](../scripts/validate_raw_plateau_acceptance.py)
reconstructs the lower carry transitions
and both center parities separately, applies the pruning theorem's
finite obligations, and checks every reachable graph edge and longest
path. Small complete scalar membership comparisons provide additional
finite controls for preservation of acceptance: 38,772 low-one targets
in bases 3 and 6, raw predecessor depths one through four, and output
widths two through six. Each compares the scalar integer chain, the
independent reduced recognizer, and the production wrapper. The three
complete graph audits reconstruct 238 states and 232 edges.
The [validation report](../results/raw_plateau_acceptance_validation.json)
records these checks. Production sources,
generator, validator, independent reference tools, old prerequisite
artifacts, and new results are bound by SHA-256 hashes.

## 8. Failed and incomplete completion searches

Before selecting the finite recursive obligation, a direct arbitrary-
suffix breadth-first search started from the six original prefix states
after $`s_1=s_2=b-1`$. Its first extension already had 9828 distinct
successors. After expanding 798 of those successors, it had discovered
1,302,338 second-layer successors and checked 2,626,668 candidate pair
transitions. It stopped at its 20-second cap. This was not a complete
coaccessibility calculation, and it gave no emptiness conclusion.

A randomized unpruned continuation search used seed 163406, up to 100
pair steps per walk, and up to 40 sampled low digits at each step. Its
30-second cap stopped it after 8117 starts, 15,729 surviving pair steps,
and 732,398 candidate pair tests. No accepted completion was found.
A walk could stop merely because its sampled attempts failed; these
counts cannot establish absence of an accepted word.

After pruning, the four original longest surviving critical-prefix
states (indices 48, 49, 52, and 53 in the old base-1634 depth-six BFS
ordering) had respectively 69, 1, 0, and 0 arbitrary-pair successors.
None accepted a center. The last two are therefore empty even under
a one-step continuation test. A full suffix BFS from these four states
still grew rapidly: it stopped after 13 complete expansions with
11,105 discovered states and 11,101 edges, exceeding its 10,000-state
cap. It did not classify the two surviving branches or improve the
six-image certified bound beyond 10.

A second randomized search used the pruned transitions, seed 1634061,
up to 50 pair steps per walk, and 500 randomly ordered low-digit
attempts per step. Its 25-second cap stopped it after 354 starts,
1106 surviving steps, and 434,306 candidate pair tests, again without
an accepted witness. This is also only a bounded unsuccessful search.

A more expensive recursive condition checked one additional arbitrary
pair of survival below each delayed-digit obligation. A 25-second run
stopped after 76,700 reduction queries and the first 16 old critical
states, before producing a complete graph. A separate targeted check
of old states 48 through 53 completed in 146,348 queries; it removed
52 and 53 but retained 48 and 49. This condition was not needed for
the preserved certificate and is not used to claim a stronger bound.

Finally, exploratory predecessor depths seven through ten gave the
same pruned base-1634 counts 52/50/9 as depth six. Depth eleven reduced
them to 42/40/7, and depth twelve gave 38/36/7. The complete preserved
deeper checkpoint uses depth eleven, the first tested depth improving
the bound to eight. Neither the equal earlier values nor the equal
longest paths at eleven and twelve prove stabilization of the image
languages or complete coaccessibility.

The useful next distinction is between proving a residual language
empty and merely failing to find a center. The current finite recursion
makes the former inference sound on a strict subset of branches. A
full classification or an explicit deeper accepted witness remains
open.
