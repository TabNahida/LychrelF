# All-width radius-three exclusions from endpoint and carry reductions

**English** · [简体中文](core-endpoint-graph-reduction.zh-CN.md) · [Topic index](topics.md)

## 1. Result

In each of bases **14, 20, 24, and 36**, no fixed-width core satisfies

```math
F^6(W)=E^3(W),\qquad E(W)=(b-1)W0, \qquad\text{(1)}
```

with all six core maps defined. This excludes a twelve-step ordinary
reverse-and-add return in this shell-core architecture, at **every core
width**. The equation permits returns of smaller primitive period; the
negative result therefore excludes those as well at this radius. It is
not an exclusion of arbitrary Lychrel trajectories in these bases.

Together with the earlier all-width exclusions at radii one and two,
this forces any normalized shell-core cycle in these four bases to have
radius at least four, hence an ordinary reverse-and-add return period
of at least sixteen within this architecture.

The subsequent [image-language reduction](core-image-language.md) also
excludes radius four at every width in these four bases, raising this
minimum to radius five, or twenty ordinary reverse-and-add steps.

The previous radius-three folded graphs were resource-limited and
inconclusive. The present result uses a proved existence reduction,
finite phase reachability, complete reduced graphs, and a separate audit.
It does not infer completeness from a larger unsuccessful sample.

| Base | Complete retained states | Retained edges | Certified dead edges removed | Direct short cores checked |
|---|---:|---:|---:|---:|
| 14 | 975 | 974 | 205,904 | 29 |
| 20 | 60 | 59 | 22,766 | 2 |
| 24 | 72 | 71 | 16,530 | 2 |
| 36 | 212 | 211 | 133,206 | 73 |

All retained states were expanded. There are no accepted centers and no
short-core witnesses. The full graphs are in
[`endpoint_pruned_radius3_reduced_graphs.json.gz`](../results/endpoint_pruned_radius3_reduced_graphs.json.gz).
The implementation is
[`endpoint_pruned_core_returns.py`](../scripts/endpoint_pruned_core_returns.py).

## 2. Rotating a cycle selects one exterior carry state

The [padding theorem](long-core-returns.md) proves, with equivalent
definedness, that F commutes with E. Any return F^(2r)(W)=E^r(W) can
therefore be stripped of all initial padding and viewed as a normalized
cycle of 2r core steps with r absorbed pairs in total. In particular at
least one step absorbs a pair.

Cyclically relabel the normalized phases so phase zero is immediately
before such an absorption. This changes neither the number of steps nor
the total absorption count. Its new starting core V again obeys

```math
F^{2r}(V)=E^r(V). \qquad\text{(2)}
```

By the [endpoint theorem](core-endpoint-dynamics.md), its last digit is
q=ceil(b/2), and its first digit is q or q-1. Leading zero remains
permitted when q=1. The first raw image F(V) begins with b-1 and ends
with zero. Every subsequent raw image has at least that much padding,
since padding commutes with F. Thus **all** intermediate raw phases have
outer digit pair (high,low)=(b-1,0).

This restriction gives one initial state of the original folded graph.
For its first core-map layer, the four exterior carry bits are

```math
(c_l,c_r,d_l,d_r)=(1,\mathbf1_{2\mid b},1,0). \qquad\text{(3)}
```

For every subsequent layer they are

```math
(c_l,c_r,d_l,d_r)=(0,1,1,0). \qquad\text{(4)}
```

To check (3), the first central low digit is q-1 and the high digit is
q+c_r-1. Their sum must be b-1 in order to produce output low digit
zero and output high digit b-1. Therefore 2q+c_r-2=b-1, giving c_r=1
for even b and zero for odd b. The two output carries are forced to
one and zero respectively. For (4), incoming low digit zero forces
central low digit b-1, central high digit zero, and the displayed bits.

The original radius-three initialization has 64 states in each of the
four bases studied here; the rotated initialization has exactly one.
This is an **existence equivalence after normalization and phase
rotation**, not equality of the languages accepted from the original
and restricted initial states. A core omitted by this restriction may
still return, but some rotated normalized phase of that cycle must be
accepted by the restricted search.

## 3. A single phase index tracks all unresolved endpoints

Let X^j=F^j(V) be the raw intermediate core, and let V_j be its complete
normalization. Write

```math
X^j=E^{s_j}(V_j),\qquad
0=s_0\le s_1\le\cdots\le s_{2r}=r. \qquad\text{(5)}
```

Here s_j is the cumulative number of absorbed pairs in the normalized
orbit up to phase j. Equation (5) follows inductively from commutation,
not merely from a digit-pattern guess. The chosen starting phase also
has s_1>=1. Each V_j lies on the same indefinitely defined normalized
cycle, so its endpoints obey the theorem.

At radial depth i, a raw phase X^j has one of two situations:

* If i<s_j, its newly exposed pair is exactly (b-1,0).
* If i=s_j, its pair is the normalized pair (h_j,d_j), where
  d_j belongs to the halving set D_b and h_j is d_j or d_j-1.

Once i>s_j its outer endpoint has already been checked; no further
endpoint restriction is imposed on its interior digits.

Because the s_j are nondecreasing, phases whose normalized endpoints
have been exposed always form an initial segment. A single integer k
therefore records the last resolved phase. During one radial layer,
newly resolved phases must continue this segment. Once a still-padded
phase appears, every following unresolved phase must also be padded.
If a newly resolved phase is followed by a still-padded one, that step
absorbs at least one pair, so its normalized last digit must equal q.

This implements the full endpoint restriction with one front index,
rather than an independent flag for every phase. Since s_j<=r for all
j, all endpoints are resolved after processing depth r. Thereafter the
front is constant and no longer enlarges the effective state space.

In particular, an edge processing depth r must leave front k=2r.
If any unresolved phase still exposed (b-1,0) there, it would have
s_j>=r+1, contradicting s_j<=s_(2r)=r. This is the justification for
the explicit stage-r frontier check. It is applied to such edges, not
as a prerequisite for an earlier accepting center. A core of width
2r-1 may finish at the odd center before depth r is processed; its
remaining intermediate digits are then supplied by the exact central
triangle. Likewise, when an exposed endpoint is a single central
digit, its high and low copies coincide and satisfy the same endpoint
test. No unprocessed endpoint is silently assumed to have been read.

The original folded state caps its queue warm-up counter at r. The new
wrapper retains an inward-stage counter capped at r+1, so that the
first-layer restriction h_0 in {q-1,q} is applied **only once**, including
when r=1. Omitting this distinction would incorrectly impose an exterior
condition on interior digits.

## 4. Sharing arithmetic across input digit pairs

The original folded transition chooses the next low and high input
digits independently. The first core-map layer depends only on their
sum S, where 0<=S<=2b-2. All later layers at that radial depth depend
only on their predecessor's computed low digit and on the high digit
stored in the source state.

It is therefore exact to solve the arithmetic once for each S and then
expand every pair (x,y) with x+y=S. Only the queue updates and the
first-layer high-digit restriction distinguish those decompositions.
For r=1 the final high target itself equals y; it is checked separately
for every decomposition. This detail preserves the radius-one control.

This change reduces repeated arithmetic from b squared input pairs to
2b-1 sums. It is an enumeration reordering and changes no edge set.

## 5. Backward phase reachability and safe removal of dead ends

For a fixed folded source state, each core-map layer has known old
carry bits c_l,c_r,d_l,d_r and a known high input H, except that the
first layer uses the newly selected sum S. For a candidate incoming
low digit x, put P=x+H. Its exact local possibilities are

```math
\begin{aligned}
(c_l',z_l)&=\mathrm{divmod}(P+c_l,b),\\
z_h&=P+c_r'-bc_r,\\
(d_l',x')&=\mathrm{divmod}(z_l+z_h+d_l,b),\\
H'&=z_l+z_h+d_r'-bd_r,
\end{aligned} \qquad\text{(6)}
```

where c_r',d_r' independently range over zero and one, and both z_h
and H' must be digits. For the first layer replace P by S.

The final low target is known from the low queue. The final high target
is also known from the high queue when r>=2, or from the selected input
high digit when r=1. Work backwards through the 2r layers. At the last
layer retain precisely local possibilities reaching the prescribed
target digits. At each earlier layer retain a local possibility only
if x' belongs to the allowed incoming-low set of the following layer.
The resulting finite tables enumerate every arithmetic continuation.
For r=1 the high target is deferred until the input pair is expanded;
the backward table is then a necessary superset until that last check.

Endpoint-front constraints are deliberately not used in this backward
pass. An empty table proves that **no unrestricted arithmetic edge**
leaves that source state, independently of the endpoint reductions.
The forward pass then traverses surviving table entries and applies
the endpoint-front checks. This combines two different kinds of exact
constraints without treating either as sufficient for a full return.

There is also a useful immediate checksum on the last output pair L,H:

```math
H-L+d_l+bd_r=d_r'+bd_l'\in\{0,1,b,b+1\}. \qquad\text{(7)}
```

It follows by subtracting the low equation from the high equation in
(6). The independent validator uses (7) to reject many dead states
before doing its own phase propagation.

### Center acceptance must precede deletion

A state with no outgoing arithmetic edge can still be an accepting
odd center. Furthermore an even center belongs to its **incoming edge**,
and cannot be inferred solely from the target state. Therefore a child
is deleted only after all three facts have been checked:

1. The incoming edge is not an accepting even center.
2. The child is not an accepting odd center.
3. The child's backward arithmetic tables are empty.

Any longer accepting path would need an outgoing edge from that child,
which fact 3 excludes. Facts 1 and 2 exclude immediate acceptance.
Deletion therefore preserves every accepted path from the rotated
initial state. These checks are performed even for targets not inserted
into the saved graph; their counts are recorded as certified dead edges.

## 6. Centers, short cores, and completeness

The original odd- and even-center equations are unchanged. They complete
the small central triangles left by the folded fronts, and each positive
graph witness is independently checked by whole-integer core arithmetic.
The new endpoint tests act only on actual exposed endpoint pairs; they
do not replace the center conditions.

The original queues warm up at core width 2r-1. Every shorter core is
checked directly, retaining every value allowed by the two proved
[modular checksums](core-period-congruences.md). The chosen phase must
have endpoints q and q or q-1 and its first image must actually absorb
a pair. This is exactly the same phase selection used for the graph.
If a hypothetical return rotates to a core shorter than 2r-1, this
direct check covers it; otherwise the folded graph covers it.

Combining the phase-rotation equivalence, the endpoint-front necessity,
complete arithmetic generation, safe dead-end deletion, exact centers,
and complete short-core enumeration proves the all-width scope of the
four negative results. Resource limits are checked between complete
state expansions. A capped graph remains explicitly inconclusive.

## 7. What changed from the bounded experiments

Selecting one initial state and adding endpoint-front checks alone did
not resolve every case. With a 100,000-state bound the exploratory
base-14 graph still stopped after discovering 100,031 states. Its
base-36 counterpart was also resource-limited. The intermediate record
is retained in
[`endpoint_pruned_radius3_graphs.json.gz`](../results/endpoint_pruned_radius3_graphs.json.gz).

Grouping input pairs by their sum completed the base-20 and base-24
graphs at 22,826 and 16,602 states, respectively. Those complete
untrimmed records remain in
[`endpoint_pruned_radius3_bases20_24_graphs.json.gz`](../results/endpoint_pruned_radius3_bases20_24_graphs.json.gz).
Their large sets of terminal states motivated the backward phase tables
and center-aware dead-end deletion. That exact reduction completed all
four bases, with the much smaller counts in Section 1. The largest
retained radial path uses three edges in base 14 and two in the other
three bases; discarded children cannot accept or continue. This finite
outer-layer obstruction is why the conclusion reaches arbitrary widths.

Binary and base-26 positive controls are retained in
[`endpoint_pruned_radius3_controls.json.gz`](../results/endpoint_pruned_radius3_controls.json.gz).
The binary graph completes with 4,757 retained states. The base-26 run
finds its known returning core but remains capped before classifying
all radius-three cores. Neither control is claimed to establish whether
primitive twelve-step cores exist there.

## 8. Independent audit

[`validate_endpoint_pruned_graphs.py`](../scripts/validate_endpoint_pruned_graphs.py)
checks **every one of the 1,319 retained states** in the four complete
negative graphs. For each state it regenerates the unrestricted outgoing
edges using the earlier generator, reconstructs every intermediate low
and high digit from those edges, and separately checks the endpoint
front. This complete edge set must equal the new backward-table generator.

The audit then inspects all **379,721 endpoint-filtered edges**. Every
missing edge must have failed both center tests and lead to a state
with no outgoing arithmetic continuation. For those 378,406 deleted
edges, the validator independently propagates **forward sets of low
digits**, in contrast to the generator's backward tables. It imports
neither the backward table routine nor the endpoint-update routine.
All retained vertices are reachable from the single initial state,
and every retained vertex is expanded.

As a separate check on center and phase-selection semantics, 45 accepted
word counts agree with direct integer enumeration across 42,138 words
in bases 2 through 6, radii 1 through 3, and the stated short widths.
Five positive accepted words are preserved. The detailed audit record is
[`endpoint_pruned_graph_validation.json`](../results/endpoint_pruned_graph_validation.json).

```bash
python3 scripts/endpoint_pruned_core_returns.py \
  --bases 14 20 24 36 --radius 3 --max-states 100000 --max-seconds 30 \
  --output results/endpoint_pruned_radius3_reduced_graphs.json.gz
python3 scripts/validate_endpoint_pruned_graphs.py
```

The separate [normalized-core termination study](normalized-core-termination.md)
excludes arbitrary periods meeting bounded initial widths. Its candidate
progression and completeness argument were reviewed independently:
the middle-digit congruence has the correct sign, leading-zero cores
are retained, and following every candidate to actual failure or an
exact repeated state supports the claimed period-independent scope.
That result complements (1), which fixes a radius but permits every width.

The [base-six exterior potential proof](exterior-growth-bounds.md) was
also reviewed separately. Its sixty endpoint transitions correctly form
a necessary graph for sufficiently long canonical words, and fixed
boundaries make a growing return a closed endpoint walk. All 120
inequalities for the displayed potentials were independently checked.
No canonical-width or endpoint-return gap was found.
The follow-up [equality-language derivation](exterior-equality-language.md)
was also reviewed: a tight closed walk avoiding its anchor uses only the
alternating subcycle, while anchored first returns give precisely the
stated atoms. The parallel high-carry choices remain present in the
transition table, as required before any later interior search.
