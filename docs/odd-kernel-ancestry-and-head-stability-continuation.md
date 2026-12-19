# Ancestry ceilings and persistent-head stability

This continuation sharpens the temporal questions left by the
[compatible-center checkpoint](odd-kernel-compatible-center-continuation.md).
Three specified compact critical-entry prefixes have ancestry depth
exactly one. In base nineteen, a persistent head forces a complete
stationary block, and the nonconstant second-pair four-cycle admits
exactly three consecutive full traversals. None of these statements
constructs an infinite finite-seed auxiliary orbit or a new ordinary
Lychrel number. The broad research objective remains unresolved.

We use retained-width Q: form V=X+R_n(X); when V<b^n, set
Q(X,n)=(V+R_n(V)+1,n+1). R_n reverses all n digits, including zeroes.
Radial prefixes consist of genuine, disjoint outside pairs.

## 1. The compact jump has a sharp limit on its past

The preceding compact family has

    nu=24r+9, b=5*2^nu-5, p=nu+2, r>=0.

It supplies actual histories X -> Y -> Z with stationary-prefix lengths
0 -> 0 -> p and initial width 2nu+5. The new
[ancestry-ceiling theorem](compact-prefix-ancestry-ceiling.md) proves
that each of the three earliest-defect intermediate prefixes C can
occur at Y=Q(X), but cannot occur in Q^2(V) for any retained word V.
The three C differ only in their two final symbols and share a
forbidden prefix of length nu. Thus these specified intermediates have
maximum attainable ancestry depth exactly one, independently of their
finite center, width, and exterior digit splitting.

The proof tracks two unrestricted inverse carry rows. A four-phase
affine invariant covers every possible carry choice, with no assumed
alignment filter. The product has at most 24 states at each cut and
becomes empty at the nu-th pair. Every full p-pair word would require
a two-map source of width at least 2p-2=2nu+2, so pair creation at the
center cannot bypass this obstruction. The symbolic raw-prefix result
holds more generally for nu=1 modulo four, nu>=5; the stationary-root
corollary uses the inherited positive family above.

The uniform certificate checks 4,064 raw carry choices over unbounded
parameter domains. Fixed parity rejects 2,032, uniform digit inequalities
reject 1,704, and 328 are uniformly legal row edges. The induction has
80 generic product transitions and three exactly checked initial layers.
There are no ambiguous branches. Eight bounded integer controls through
nu=249 support the certificate without establishing its quantifiers.

This rules out a third-map entry into T through these three particular
penultimate prefixes. It does not exclude other penultimate prefixes,
other large jumps, or third predecessors of T itself. In particular,
the previously proved unbounded jumps across bases remain valid; their
specified jump sources, when realized as images, can only be first images.

A shorter [image-prefix inequality](compact-constructor-ancestry-obstruction.md)
also gives a reusable obstruction. In any base b>=5, an image with
2<=A0<=b-2 and 1<=Delta=A1-A0<=b-4 must satisfy

    Delta<=A2<=b+Delta+1.

It excludes every digit splitting and center of the old constructor's
first three source pairs. Its surviving alternative carry pattern 010
is necessary locally; the longer two-row proof above excludes its
extension to the entire specified compact prefix.

## 2. A base-nineteen persistent head forces the stationary block

For b=19 write S=(16,23,9). The
[persistent-head theorem](base19-persistent-head-stability.md) proves:
if a hypothetical infinite Q orbit eventually keeps outside pair 16,
it eventually keeps the full prefix S. The inherited inverse-S theorem
then propagates S backwards to every image from time one.

The proof includes all possible second-pair transitions, including
excursions through the stationary value 23. It successively extends
exact finite spatial relations from two to five pairs, removing states
with no possible infinite continuation. At radius five, all 4,168
edges in the 2,060-state survivor set point to S. An independent
implementation reconstructs every vertex, edge and removal layer
directly from the raw column equations. Arbitrary graph paths are
never assumed to have compatible centers through time.

Combining this result with the all-width temporal stripping theorem
gives a normal form for every hypothetical infinite base-nineteen orbit.
For some k<=floor(n/6), its initial source has k triples from
T={7,16} x {23,32} x {0,9}; removing those triples leaves a center c
of width n-6k, and

    Q^u(C)=S^k[Q^u(c)] for every u>=2.

The center has an infinite orbit visiting summary 000000 infinitely
often. Here the exterior notation describes radial pairs and the
remaining center is the exact retained integer. Allow k=0. The initial
source need not itself have an S shell. This reduces the unresolved
infinite-orbit problem to recurring low-summary centers; it does not
exclude them.

The separate [finite head-exit theorem](base19-finite-head-exit.md)
makes this recurrence quantitative. An actual image with head 16 but
without S must change its head to 15 within 33 maps; at retained width
at least ten, 27 maps suffice. An exact hierarchy avoiding S has
pruning budgets 5,7,8,7 and an empty final survivor set. The inverse-S
theorem prevents a missing S from appearing later, and the small-width
guard supplies the uniform 33-map bound. Optimality is not claimed.

After a sufficiently late 000000 visit on an infinite orbit, subsequent
visits are separated by at most 38 maps, improving to 32 once widths
are at least ten. Thus the center in the normal form eventually has
low-summary visits with gaps at most 32. This bounds the gaps; it does
not prove that such a recurring center can survive indefinitely.

## 3. Exactly three consecutive traversals of the nonconstant cycle

The [all-width cycle bound](base19-nonstationary-cycle-bound.md) proves
that a head-16 segment following

    24 -> 25 -> 27 -> 32 -> 24

can complete at most three consecutive full traversals. The bound is
attained by the width-nine low-first word

    [16,18,8,0,12,0,0,7,0].

Its second sums at times zero through twelve are

    25,27,32,24,25,27,32,24,25,27,32,24,25.

All thirteen states have head 16. The head first changes at time
fifteen. This improves the preceding two-traversal witness without
supplying an infinite compatible cycle.

The proof uses the complete 202,612-vertex five-pair graph, with every
output set checked against an independent raw-column implementation.
A rank certificate bounds paths by 13,12,11,10 maps from initial
phases 24,25,27,32. Complete checks of all 112,560 radial profiles at
widths four through nine close the short-center boundary. The last
three phase bounds are attained; the exact map optimum from phase 24
remains between nine and thirteen. The exact three-traversal conclusion
counts twelve maps, rather than twelve displayed states.

## 4. Evidence and open questions

The [new checkpoint](../results/odd_kernel_ancestry_head_stability_verification.json)
preserves 2,507 inherited direct non-overview file bindings. Only
README.md and docs/experiments.md are updated among inherited files.
New reports bind their source proofs and implementations, and separate
reviews check the uniform algebra, exact graph construction, finite
width guards and literal trajectories. Inherited broad suites and
large root or inverse-language computations are not repeated.

```sh
python3 -B scripts/check_odd_kernel_ancestry_head_stability.py
```

The compact ancestry ceiling applies to a specified three-prefix branch,
not the entire critical-entry language. The base-nineteen normal form
leaves infinitely recurring low-summary centers open. Other bases,
short-kernel entry at their prescribed horizons, and ordinary Lychrel
existence still require further arguments.
