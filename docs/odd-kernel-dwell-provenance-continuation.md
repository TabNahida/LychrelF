# Head drift, two-predecessor edges, and critical-prefix entry languages

This continuation preserves the
[jump/provenance checkpoint](../results/odd_kernel_jump_provenance_verification.json)
and adds width-independent head restrictions and an exact critical-prefix
projection. The trajectory restrictions cannot be expressed by deleting
individual summary edges. The work also identifies two precise
limitations of deeper ancestry and truncated-prefix searches.

## 1. A universal terminal head and summary dwell bounds

Write b=2m+1, and let A be the outside radial pair of a retained word
of width at least two. The new
[head and dwell theorem](odd-summary-dwell-and-head-trap.md) proves:

* A run of r consecutive 000000 summaries satisfies
  2^(r-1)(A_0+1)<=m. Its length is at most 1+floor(log2(m)),
  independently of the retained width.
* A run of 011011 summaries starting with A_0<=b-4 satisfies
  2^(r-1)(b-3-A_0)<=m-2.
* In every odd b>=11, an actual Q image with A=b-2 stops after at
  most three further defined Q maps. Base 11 attains three.

The first two statements follow from exact head drift and the summary's
permitted head interval. The third uses image adjacency: a small head
distance from b forces the next inner pair to be large. It treats the
literal width-two and width-three centers separately. It is not based
on a maximum width or a trajectory census.

Combined with the inherited summary relation, these results give a
necessary dichotomy for any hypothetical infinite finite-seed Q orbit
in b=16t+3, t>=1. Either 000000 occurs infinitely often, with each run
bounded as above, or the orbit eventually keeps summary 011011 and
head b-3 forever. Its inward first carry must then always be one.
Every surviving actual-image 000011-to-000000 transition resets the
head exactly to zero. Neither alternative has been excluded.

Independent whole-integer controls check 102,984 complete radial
profiles, 49,163 head-drift cases, and 2,568 actual-image head traps.
There are 392 zero-inward-carry traps and 145 surviving zero-head
resets. These finite controls complement the universal proof, and
separate reviewers audit the proof and its implementation.

## 2. The thirty-edge relation cannot be reduced uniformly

The [two-predecessor certificate](odd-summary-two-predecessor-witnesses.md)
shows that the edges

    odd 000000 -> 011000,   odd 011011 -> 000011

have sources with two genuine predecessors in every b=16t+3, t>=1.
Both need wider witnesses than the earlier width-six probe found.
Three affine carry certificates and ten finite parameter cases cover
the entire family. All thirty edges of the containing relation are
attained after two predecessors at b=19. Therefore thirty is the
exact union of possible edges over this family of bases.

This is not a proof that all thirty occur in each fixed base, at
every greater predecessor depth, or along arbitrary concatenated
paths. In particular, the infinite all-000000 graph path is already
excluded by Section 1 despite every individual edge being realizable.
The next useful refinement must retain more information than this
finite-depth edge list alone.

## 3. Shorter critical-prefix languages retain temporal ambiguity

The [critical-prefix study](critical-prefix-entry-languages.md) replaces
the full root by its prefix ending one pair after the first critical
column. Its necessary inverse languages avoid that target until a
specified entry time. Four explicit finite tails realize every single
edge of the projected prefix relation in odd b>=5, but successive
edges need not use compatible tails of one evolving word.

At b=5, the complete three-pair graph has 729 vertices, a target basin
of 74 vertices, and a non-target cycle core of 50. A five-cycle with
a seven-edge exit gives arbitrarily long necessary first-entry paths
of lengths 5j+7. Every displayed edge has an exact finite-word witness.
No actual orbit realizing their concatenation is asserted. The target
itself cannot leave and return within this complete projected graph.

At b=147 and b=515, the first twelve avoiding inverse layers are
nonempty and pairwise disjoint. Their unions contain respectively
69,918,335 and 469,089,279 necessary prefixes, represented compactly
by exact language DAGs. Each bounded union has empty cycle core after
twelve pruning rounds. Neither a delay bound beyond twelve nor
acyclicity of the full unbounded language follows. These are necessary
prefixes, not that many actual trajectories or short-kernel returns.

## 4. An exact intermediate projection at the first critical site

The [two-predecessor projection theorem](critical-prefix-two-predecessor-projection.md)
classifies every intermediate prefix C in a relation chain W -> C -> T,
for every stationary-positive odd b>5 with a critical site. Here T ends
one pair after the first critical site j. If ell is the length of the
consecutive B/C reference-class run immediately before j, there are
exactly 3(ell+1) possible C. For a first entry, remove T itself, leaving
3*ell+2 possibilities.

The list consists of T, two direct critical pulses, and three possible
endings for each of ell earlier entries into that B/C run. Necessity
extends the inherited three-height and exact-lift arguments to this
shorter endpoint. Sufficiency has a new explicit raw-carry construction
with constant second carries. No bounded enumeration is used to infer
the count. An [independent review](../results/critical_prefix_two_predecessor_projection_review.json)
reconstructs the complete raw two-row projection in 22 bases, finding all 147 predicted words without
imposing the height restriction or deleting carry switches.
The producer's ten-base controls separately close all 120 edges for
its sixty intermediate words. Sixteen parity/carry cases certify 96
digit/input inequalities and four root inequalities on all m>=4.

This is a uniform classification of two edges in the existential
prefix relation. Each edge closes with a finite tail, but their tails
need not agree under Q. It gives no bound on inverse depth and does
not certify a short-kernel return. It supplies a small, explicit list
of penultimate branches for the next temporal analysis.

## 5. Verification and next obligation

The [new checkpoint](../results/odd_kernel_dwell_provenance_verification.json)
preserves 2,477 prior direct non-overview bindings and binds every new
proof, script, and report. Only README and the experiment index change
among inherited files. Run:

```sh
python3 -B scripts/check_odd_kernel_dwell_provenance.py
```

The checkpoint checks saved source hashes, scope flags, counts, new
document links and source syntax. It independently replays the new
three-step witnesses and symbolic carry certificates without running
the old suites or large inverse-language products.

The remaining proof obligation is temporal: combine the evolving head,
inner carries, and finite-center ancestry across many maps, especially
at the prescribed short-kernel return horizons. The b-3 head alternative
does not yet force the second stationary pair or a critical-cut entry.
The indefinitely repeated zero-summary excursions are also unresolved.
This continuation proves neither arbitrary Q termination nor universal
short-kernel return exclusion, and supplies no new ordinary Lychrel
construction. The broader research goal remains active.
