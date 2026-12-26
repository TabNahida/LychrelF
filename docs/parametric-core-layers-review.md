# Independent conceptual review of the symbolic layers and base-27026 family

**English** · [简体中文](parametric-core-layers-review.zh-CN.md) · [Topic index](topics.md)

## Finding

No conceptual defect was found in the reviewed symbolic elimination,
exact-domain breadth traversal, or ordinary base-27026 family proof.
The classification is for the stated four-half-step return equation at
core widths at most fifteen. The family proof covers every integer
shell parameter `k >= 1`; it does not depend on the polynomial engine's
larger sufficient threshold or on extrapolating finite trajectory tests.

This review preserves all owner sources. Its companion report binds the
reviewed sources and artifacts by SHA-256. The review does not rerun the
full original 256-carry breadth reconstruction; that separate exhaustive
validator remains the independent all-layer computational check.

## 1. Exceptional paired carries are complete

Write the two legal output digits of a paired addition as

```math
y_L=s+e_L-be'_L,\qquad y_R=s+e'_R-be_R.
```

Their difference is

```math
y_L-y_R=e_L-e'_R-b(e'_L-e_R).
```

If `e'_L = e_R`, the ordinary branch is retained for both choices of
`e'_R`, with the reconstructed digit bounds deciding legality. If
`e'_L != e_R`, there are exactly two cases:

1. `e_R=0, e'_L=1`. The difference is `e_L-e'_R-b`.
   A legal digit difference cannot be below `1-b`, forcing
   `e_L=1, e'_R=0`. The difference is then `1-b`, so
   `(y_L,y_R)=(0,b-1)` and their sum is `b-1`.
2. `e_R=1, e'_L=0`. The difference is `e_L-e'_R+b`.
   It cannot exceed `b-1`, forcing `e_L=0, e'_R=1`.
   Then `(y_L,y_R)=(b-1,0)`, again with sum `b-1`.

Thus the exceptional branch exists only with unequal old carry bits
and on the exact sum-equality subdomain. The implementation retains the
ordinary branch on that subdomain as well. Iterating both high carry
choices and checking both digits removes the incompatible exceptional
high bit. The same argument applies independently to the lower z pair.
No endpoint case is lost and no generic-base assumption is used.

## 2. Algebraic elimination and exact base domains

The high output digit and the y-pair sum follow directly from the two
h columns. Solving the y-pair sum determines `f_L` with division by two.
Solving the z-pair sum then determines the new low digit, also with
exact division by two. Substitution gives the original eight column
equations. The checked digits are precisely

```text
high, f_L, y_L, y_R, f_R, low, z_L, z_R.
```

The new integrality check on `f_L` is necessary in the staged elimination.
It removes no original legal edge because an original `f_L` is a digit.
The additional check on the new low digit completes integrality; all
other expressions are integer combinations of previously integral
quantities and carry bits. The surviving target state and the even and
odd center predicates coincide with the frozen original equations.

For each fixed carry choice, every bound is a linear inequality in the
base, every integrality condition is one linear congruence, and every
exceptional condition is an exact affine equality. Intersecting them
with an interval and arithmetic progression produces precisely another
such domain or the empty set. The implementation keeps separate
exceptional domains, including singleton bases. No union of unrelated
base classes is silently collapsed.

The four initial states and exclusion of bases outside `b=2 mod 4`
are explicit dependencies on the earlier universal core-base theorem.
The dyadic accepting-path rigidity theorem justifies singleton
acceptance. This review checks those dependencies and how they are
used; it does not present the new breadth run as a fresh proof of them.

## 3. Breadth merging and classification scope

At depth d the odd-center width is `2d+1` and an even acceptance on an
outgoing edge has width `2d+2`. The final width-fifteen layer therefore
needs no outgoing edges. Both parities are covered at every preceding
width, including width one at initialization and width two on its
first transition. The earlier arithmetic obstruction excludes the
empty core.

A node key contains both its full affine/carry state and its exact
remaining base domain. Replacing two parents with the same key by one
parent preserves existence at every permitted base: all future digit,
carry, and center constraints depend only on that key. Different depths
are not merged. The construction therefore classifies existence and
minimum width, while making no claim to enumerate every core word or
every historical carry derivation.

The cap is a hard failure, not a silent truncation followed by a
complete-status report. The width-fifteen artifact records an unreached
cap and all eight complete layers. Its 351,821 states, 351,817 generated
edges, and 180 retained acceptances are consistent with the claimed
breadth boundary. Positives are also checked directly as integer return
equations. The canonical frontier hashes allow the separate 256-carry
validator to compare exact sets, beyond aggregate counts.

## 4. Literal proof for every base-27026 shell parameter

The outer arithmetic classification applies to this particular shell
architecture. Complete modular orbits establish the order 27029 and
exponent 22532 of three modulo 54059, with minus one absent. Their
difference gives outer prefix width 4497. The second new core base,
51326, has an orbit of order 5100 modulo 102659 that omits three;
this excludes this shell architecture at every prefix width in that
base, rather than excluding arbitrary Lychrel constructions.

The scalar outer recurrence is checked through the first target state,
including its unique finite path. The full U, V, P, Q digit arrays obey
all four outer identities. The review additionally checks the displayed
construction equation `p=b^a+b^(a-1)-1-u`, divisibility and range of
`(p-u-1)/b`, and the specified-width reversal that defines v.

For the core, all four integer half-steps satisfy their width bounds and
end in the literal word `(b-1) W 0`. The odd-center affine equalities of
the new base-27026 and base-51326 paths are independently recovered from
rational coefficients, yielding exactly the displayed isolated roots.

For each phase, literal block concatenation constructs its value and
reversal as polynomials in `q=b^k`. A fixed block contributes its exact
value and width; a run of length `k-1` contributes scale `q/b`, which is
valid for every `k >= 1`, including the empty run at k=1. Reversing the
block order and each fixed block gives the full fixed-width reversal.
The coefficient identities therefore prove the three phase transitions
and the final `q -> bq` return for every permitted k. They are not
polynomial fits to the four tested k values.

All fixed digits are legal and the first digits of the phase words are
nonzero. The endpoint pairs `(1,27023)` and `(27025,27024)` remain
unequal for all k. Thus every phase is canonical and nonpalindromic;
induction on the exact four-phase cycle proves nonpalindromicity at
every ordinary reverse-and-add iteration from every A_k. This is the
step that turns a core return into an ordinary Lychrel family.

The minimum width thirteen is a result about cores in the specified
return equation. Neither the proof nor this review claims globally
shortest Lychrel seeds or a decimal-base result from the displayed
integer's decimal encoding.

## 5. Reproducible review controls

```bash
python3 scripts/review_parametric_core_layers.py
```

The companion performs bounded exhaustive paired-carry controls,
compares the staged and original symbolic successor sets only at the
first two small breadth layers, independently checks every saved
positive integer core return, recovers the two new affine center roots,
and runs the literal family audit without invoking its artifact writer.
It adds the explicit outer-construction checks described above.

These controls audit the reviewed derivations and implementation. The
all-base conclusion rests on exact symbolic domains and full completed
layers, with the separate old-256 reconstruction providing the complete
algorithmic cross-check. No finite base sample substitutes for that
claim. All earlier checkpoint artifacts remain unchanged.
