# Integration audit of the five-row and finite-center continuation

## 1. Main result and evidence boundary

The [standalone paper](odd-valuation-three-five-row-research-continuation.md)
combines an exhaustive finite parameter cover, a complete exceptional
prefix witness, finite-center structure, and an analytic encounter theorem.
The main one-critical result is

    stationary-positive, v2(b+5)=3, exactly one critical site
    => Pre^5(P1)=empty.

Base 224691 is the unique member with nonempty Pre^4(P1). This makes
five sharp for the necessary-prefix P1 statement, but does not prove
an actual five-map first entry of finite integers. From retained width
at least 2L, conditional first entry into S is at most five (at most
four outside the exception); loss and later recovery are impossible.
The two-critical theorem has an explicit order/size hypothesis and
covers an infinite family, not the whole two-critical class.

The current paper is a synthesis of the separately checked packages.
Its [composition review](odd-valuation-three-five-row-paper-review.md)
is separate from its author, but the reviewer authored the finite and
exceptional packages. That overlap is explicit; the independent
component reviewer supplies their separate mathematical audit. The
final checkpoint records these review roles and implementation
comparisons. None is proof-assistant formalization. No new ordinary Lychrel construction follows from this
continuation; existing constructions elsewhere in the repository are
unaffected.

## 2. Frozen predecessor and file policy

The authoritative predecessor is

    results/valuation_three_uniform_checkpoint_verification.json
    29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee

It contains 2300 direct non-overview bindings over 2292 distinct paths.
Its full inventory has 2295 files, including the manifest and two
overviews. All inherited non-overview bytes are preserved. Only
README.md and docs/experiments.md change among inherited files.
No commit, reset, worktree cleanup, or inherited proof rewrite is made.

The new checkpoint records its actual inventory delta and binds every
new non-overview file. It excludes its own manifest from its hash
inventory to avoid a self-reference. Its exact-inventory check is useful
at creation; after future work adds files, use preservation of this
checkpoint rather than expecting its old inventory equality to hold.

## 3. Packages and review roles

| Package | Computation or proof | Independent evidence |
| --- | --- | --- |
| [Finite remainder](odd-valuation-three-finite-remainder.md) | Every parameter 25<=m<=786425, m=1 modulo 8; adaptive reference and all four inverse rows | [Separate reconstruction](odd-valuation-three-finite-remainder-review.md), independent sum/difference equations, complete layer commitments and all stopping sets |
| [Exceptional depth](odd-valuation-three-exceptional-depth.md) | Full-root four-row witness and complete five-row elimination at base 224691 | A separate-equation checker by the package author; additional [mathematical/code review](odd-valuation-three-exceptional-depth-review.md) checks scope and all witness columns |
| [Fourth-entry centers](odd-valuation-three-fourth-entry-center-filter.md) | Exact reflected/empty/one-digit gates and q_T residual family | [Independent review](odd-valuation-three-fourth-entry-center-filter-review.md), residual-coordinate parameterization and literal arithmetic |
| [Center-return reduction](odd-valuation-three-center-return-reduction.md) | Conditional graph-cycle equivalence and all-width bounds | [Independent review](odd-valuation-three-center-return-reduction-review.md), separate graph and raw-product reconstruction |
| [Two-critical encounter](odd-valuation-three-two-critical-encounter.md) | All-history memory, unit density, character count, antipodal folding, late-phase exclusion | [Independent root review](odd-valuation-three-two-critical-encounter-review.md), separately computed rational and modular controls |

Independent equations written by one author are distinguished from
review by a separate researcher. The finite-band reconstruction does
not import its producer. Its new optimized integer sum/difference
engine is additionally compared against the frozen Fraction engine on
128 column calls per residue. The exceptional checker independently
reconstructs the reference by pending-digit recurrence rather than the
producer's coordinate decoder, checks every witness edge by forward
digit equations, and rebuilds complete local products with a different
inverse engine. The separate reviewer audits its completeness and scope.

The center-filter reviewer uses m=2h+1 and T modulo four, instead of
the author's m=8t+1 and incoming-u wedges. The center-graph reviewer
uses modular reference decoding, direct-input inverse equations and
integer reversal, differing from the author's stationary recurrence,
sum/difference columns and digit-list additions. The encounter reviewer
checks that the arithmetic family theorem applies at every exponent,
before the old source imposes its narrower valuation-two application.

## 4. Exact new evidence

| Evidence | Completed scope | What it does not establish |
| --- | --- | --- |
| Finite band | 98,301 parameters, 32 residues, 1,402 complete layers, 12,723,312 state/domain records | Local reset survivors alone do not establish root reachability. |
| Stopping-root qualification | Four parameters; 6,872 complete terminal stacks; two additional critical stops | Root orientation is retained; a later root is never used to erase an earlier possible endpoint. |
| Exceptional base | 74,154 root columns; 296,616 explicit witness row-columns; 36 local layers and 29,248 stacks | No finite-center closure or actual five-map entry is inferred. |
| Center-filter author controls | 16 unbounded affine wedges, 28,896 finite center choices, three frozen last columns | Local feasibility is not full-root feasibility. |
| Independent center-filter controls | 16 residual-coordinate domains, 224 exact inequalities, 29,200 terminal choices, 416 reflection cases | No general nonempty entering language is asserted. |
| Base 147 return graph | 73 complete vertex traces, 25 failures, 48 horizon survivors, zero edges | Surviving paths are not declared terminated. |
| Base 147 prerequisite | 18 full raw layers, 8,800 stack occurrences, first empty at absolute boundary 17 | This finite control is not universal graph acyclicity. |
| Base 147 arithmetic | 417,086 digit columns in defined maps; 418,106 including failed first-sum attempts | These are different column totals, not inconsistent trajectory counts. |
| Base 3507 short scout | 1,753 kernels, 128-map cap, 64 failures, 1,689 still defined | The empty graph instead follows from frozen minimum width 1391. |
| Two-critical encounter | 32 terminal residue cases, 36 independent small folding controls, exact density and cutoff margins | The analytic theorem is not an extrapolation from these small moduli. |

The finite-band root-stop parameters are m=25,217,7633,112345. The
first has two critical sites, the next two have traps, and the last
has the explicit full-root witness. The two later-critical stops are
m=2889 at relative boundary16 and m=46089 at boundary24. All
unstopped domains empty by boundary58. Together with the frozen
m>=786433 theorem and m=1,9,17 exclusions, the arithmetic coverage
has no missing congruence gap.

The inherited test record remains 1254 plus [28,21,14,7]. Those suites
and historical producers were not rerun. New focused proof checks and
mutation controls are recorded in their own reports. Integration reads
saved reports and bindings without repeating the large new products.

## 5. Mathematical composition checks

The finite reference pending ranges deliberately contain some extra
ordinary endpoint cases. This is a safe overapproximation for an
emptiness proof: every actual ordinary reference is retained. Both
oriented roots stop a path, with complete terminal stacks saved. A
later critical stop cannot discard a qualifying single-critical root
segment. These facts are necessary to interpret the computed layers.

The exceptional witness supplies full-root reachability where the
reset-superset product could not. Every other qualifying base has a
fourth-predecessor exclusion; the exception has a fifth-predecessor
exclusion. Adding P2/P3 gives the six-edge penultimate-S theorem.
The temporal and no-recovery consequences use this unrestricted chain
statement, not an avoiding-only product.

The center-return reduction assumes D4, a unique horizon four at the
short boundary, the exact q_T center family, exact padding, and L>=3.
It is not applied unchanged to base 224691. An acyclic graph with
longest path H gives c=2L-4>0 and the stated depth bounds; a graph
cycle gives an indefinitely defined Q orbit but still needs an ordinary
embedding and nonpalindromicity argument for a Lychrel construction.

The two-critical encounter uses only the first-site seed, before column
P-3 can be changed by a later interval. Actual root return is at L-i1>P;
the complementary-root coordinate is only a local landmark. Safe starts
end at P-8. The principal interval character contributes the density
term and is retained. Antipodal folding and the exact four-phase audit
place every counted visit in the safe interval. No second-site reset
is smuggled into that implication.

## 6. Rejected routes and outstanding obligations

The failed all-threshold fourth-predecessor conjecture, incorrect
one-root stopping scout, raw/normalized pending confusion, local-to-root
reachability gap, quick-kernel-termination shortcut, and unsafe late
window starts are preserved in the topic documents and paper.

The main outstanding finite-center problem is the union of horizon-four
and horizon-five languages at the exceptional base. Elsewhere, the
conditional m-vertex graph is exact but has not been proved acyclic
uniformly. The two-critical first-site result still leaves later-history
reset and the uncovered order/size regimes. No arbitrary Q termination
or general odd-base Lychrel conclusion is asserted.

## 7. Reproducibility

At the frozen new inventory, use

```sh
python3 -B scripts/check_valuation_three_five_row_checkpoint.py --write
python3 -B scripts/check_valuation_three_five_row_checkpoint.py
```

The checker preserves inherited hashes, checks the exact addition set,
reads every new certificate and review source binding, enforces material
scope flags, checks English text and local links, parses Python and
JSON, and checks whitespace. It does not rerun the symbolic products.
The manifest records every evidence hash and exact review boundary.

Individual new checks are available in the linked topic notes. Replaying
a producer or reviewer can update its own report; changed evidence should
be recorded as a new checkpoint revision, not a rewrite of an inherited
frozen package. The research goal remains active.
