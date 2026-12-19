# A sharp 24-step narrow-run bound in base 122

## 1. Result and hypotheses

Let Fhat be the retained-width broad center map, L its exact residual
image language, and nu its U-padding rank, as defined in the frozen
[padding-rank theorem](base122-padding-rank.md). The narrow branch is
the defined branch whose second addition overflows the source width.

Every source C in L with nu(C)=0 and retained width at least eight has
at most **24 consecutive narrow maps**. This bound is sharp. The source

    C=(467020636721267015351,10),
    radial pairs (199,109,129,115,127), no middle digit,

has exactly 24 initial narrow maps and then a broad-only map. Its full
broad trajectory has 70 successful maps. Thus the new bound concerns
one uninterrupted branch run, not the total lifetime of a mixed orbit.

The earlier [rank-zero quotient](base122-rank-zero.md) gave the upper
bound 26. The difference is that this proof retains all four exterior
pair coordinates during a short transient. A quotient class may retain
only a shorter prefix after the first departure, losing information
needed to decide whether several consecutive edges are compatible.

Rank zero is essential: the frozen
[branch-run counterexample](base122-branch-runs.md) has rank one and
95 consecutive narrow maps. The new theorem supplies neither universal
broad termination nor an infinite actual center, and produces no new
ordinary Lychrel number. No novelty claim is made.

## 2. The inherited finite rank

The 738-class rank-zero graph partitions every L source of width at
least eight and rank zero. Its narrow-only subgraph is acyclic. If rho
is its longest-path rank, every actual consecutive narrow map decreases
rho by at least one. In particular, an actual run of r more maps needs
rho>=r at its current class.

There are exactly two classes with rho>=25:

| Four-pair class | Narrow rank |
| --- | ---: |
| V=(199,109,129,115) | 26 |
| W=(199,109,129,117) | 25 |

Both are full four-pair words, so every hypothetical 25-step run begins
with exactly V or W. The next-highest classes, ending in 113 and 114,
have rank 24 and cannot start such a run. This exhausts the possible
sources using the complete frozen rank table, not a chosen search family.

L is forward invariant and nu cannot increase on L. Therefore every
later state in the hypothetical run remains in L and has rank zero.
Widths increase by one, so four actual source pairs remain available
throughout. These invariants justify applying the same partition and
rank at every time.

## 3. Complete propagation with a remaining-step condition

For a source pair sum s and forward carry state q=(a,d,e,f,p), choose
all four inward bits A,D,E,F and set

    u=s+a-122A, v=s+D-122d,
    low=u+v+e-122E, high=u+v+F-122f.

Retain precisely the choices for which u,v,low,high are base-122 digits.
Emit pair sum 242-low-p and continue with (A,D,E,F,high). The narrow
exterior root is (1,1,0,1,10). These are the complete frozen column
identities, including the pending high digit; no central carry is
declared realizable merely because it survives a prefix check.

For each four-pair word x, enumerate every four-column path from that
root. Let R(x) be the set of complete four-pair output words, retaining
all carry-labelled endpoints in the certificate. Let I(y) be the exact
inverse frontier obtained by feeding y to the residual L recognizer.
Nonemptiness of I(y) is necessary for membership in L; finite central
acceptance is not inferred from it.

For h in {V,W}, define sets C_t recursively by

    C_0={h},
    C_(t+1)={y : x in C_t, y in R(x), I(y) nonempty,
                   y has a rank-zero quotient class,
                   rho(class(y)) >= 25-(t+1)}.              (1)

Every hypothetical actual 25-step run from h has its first four-pair
word at time t in C_t. The proof is induction: actual carries occur
among the complete paths; actual L membership supplies I(y) nonempty;
rank zero supplies a unique quotient class; and the remaining
25-(t+1) maps force the displayed rank condition. Thus removing a word
by (1) cannot remove an eligible actual 25-step run.

The final condition uses the number of maps still required by the
hypothetical run. It is not an assertion that every retained word can
realize that many maps. It is a necessary condition that substantially
reduces the finite proof.

## 4. Exhaustive finite obstruction

Complete enumeration of (1) gives:

| Initial word | Sizes of C_0,C_1,... through the first empty set |
| --- | --- |
| V | 1,1,2,3,5,10,20,40,0 |
| W | 1,2,3,5,10,20,40,0 |

The V computation empties at time eight and the W computation at time
seven. Consequently neither possible source can support a 25-step
run. This proves the uniform upper bound 24 for every eligible finite
center, without a bound on its inner width.

The certificate saves every word at every stage, all source image
frontiers, and all 652 carry-labelled endpoints across 163 word
occurrences. Discarded endpoints are included, so the independent
checker reconstructs the complete relation before applying any filter.
The longest surviving prefix is still only four pairs; there is no
hidden assumption of an additional central pair at source width eight.

## 5. Actual sharpness and limits

The witness in Section 1 belongs to L with exact finite central closure
and has rank zero. Independent literal digit arithmetic checks all 71
states and 70 successful broad maps through its first undefined map.
Every saved state remains in L and has rank zero. Its first 24 branch
labels are narrow, and the next label is broad-only. This establishes
actual sharpness of the bound, not just the existence of a length-24
path in a necessary prefix graph.

The earlier seven-step narrow bound inside the hypothetical infinite
orbit's eventual recurrent region is unchanged. The present result
improves the uniform transient bound before that region is reached.
An actual infinite mixed orbit is neither constructed nor excluded.

A simple corollary covers initial L rank-zero sources of every width n:
their initial narrow run has length at most 24+max(0,8-n). If n<8,
either it ends before 8-n steps or those steps reach width eight while
preserving L and rank zero; then the theorem applies. This corollary
does not claim the optimal bound at each smaller width.

## 6. Failed approaches and why the finite proof closes

A preliminary propagation retained all full four-pair words with
nonempty L frontiers but omitted the remaining-step condition. Both
searches exceeded the 100,000-word stopping cap at time 21: 107,845
words from V and 153,359 from W. Those capped searches establish no
obstruction. They show that preserving coordinates alone can produce
a large forward tree with irrelevant short-lived branches.

A separate exploratory 25-step integer-constraint rectangle omitted
the successive image/rank filters. It was manually interrupted before
returning a solver status; no SAT, UNSAT, or unknown result is inferred.
It is not a premise of this proof. The complete enumeration in (1)
replaces that unfinished approach and needs no solver result.

Finally, the earlier bounded finite-tail scout found the 24-step
witness but could not exclude 25 or 26 at larger widths. The new
four-pair induction supplies precisely that missing all-width argument.

## 7. Verification and preservation

The producer uses the frozen forward transition implementation and
inverse carry recognizer. The independent checker uses separate Boolean
forward columns and inverse literal-high-digit equations. It checks the
inherited rank assignment by independent sink pruning, reconstructs
every exclusion frontier and endpoint, and replays the actual witness.
The proof's complete rank-zero partition is an explicitly bound frozen
premise. Changed words, endpoints, rank requirements, source hypotheses,
and unsupported termination or existence claims are rejected.

```sh
python3 scripts/certify_base122_narrow_sharp.py
python3 scripts/validate_base122_narrow_sharp.py
python3 -m unittest tests.test_base122_narrow_sharp -v
```

The predecessor is results/entry_checkpoint_verification.json, SHA-256
c4ef5fce7d7a50c4eea17a3922cbeb9cc162b4e0a29446c228b8e4ade7b4f979.
All 3,350 non-overview bindings are preserved. The new result strengthens
one branch bound while retaining the previous mathematical results and
their explicit scope.
