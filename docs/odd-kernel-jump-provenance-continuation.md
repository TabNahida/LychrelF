# Actual image provenance, block repair, and eventual early-event classes

The preceding [temporal-constraints continuation](odd-kernel-temporal-constraints-continuation.md)
gave exact one-step summary rules and a first-defect repair criterion,
but a long-center example could jump across a critical phase. This
continuation tests the proposed short-kernel restriction directly and
strengthens both the image and finite-center constraints.

The results concern the retained-width auxiliary map

    v=x+R_n(x)<b^n, Q_b(x,n)=(v+R_n(v)+1,n+1).

They do not establish a new ordinary Lychrel construction or the
universal short-kernel return exclusion. The main new negative finding
is that even actual short kernels can grow by two matching pairs in one
step. The main positive results impose more precise provenance and
finite-center conditions, and classify an unbounded early-time family.

## 1. Short kernels also have multi-pair births

The [bounded birth study](short-kernel-prefix-jumps.md) supplies two
actual short-kernel counterexamples to a
time-uniform one-pair growth bound:

| Base | Initial kernel | Source time | Output time | Matching prefix |
| ---: | --- | ---: | ---: | --- |
| 147 | K4(105) | 286 | 287 | 1 to 3 pairs |
| 515 | K3(105) | 263 | 264 | 1 to 3 pairs |

The source first three radial pairs in both examples are

    [b-3, b+4+m, b-11], m=(b-1)/2,

and the output begins

    [b-3, b+4, b-11].

The second source pair is the unique repair value at phase one. The
third source pair is already correct, and the repair exposes both
pairs at once. The actual tail after the third pair has summary 100100.
The source therefore also has a modular-matching prefix of length three
while its exact matching prefix has length one. A proposed uniform
inequality between those lengths with gap at most one is false as well.

The study checks 727 kernels and 92,460 observed states, including
all 145 local kernels in base 147 and all 513 in base 515 through the
stated bounded runs. Ten complete trajectories are independently
reconstructed by whole-integer arithmetic. All 1,330 observed growth
events are checked against the exact first-defect gate. A base-five
control supplies a third two-pair jump outside the target single-critical
class.

Both qualifying examples occur after their graph entry horizons. Neither crosses
its base's critical cut. They invalidate a time-uniform shortcut but
do not refute an exclusion restricted to the prescribed entry time or
a stronger condition specific to critical crossings.

## 2. An exact finite-center condition for an entire repaired block

The [block repair theorem](stationary-block-repair-gate.md) upgrades the
earlier necessary one-step predecessor language to an exact test with
an actual finite tail. To emit j stationary pairs, where j genuine
source pairs exist, every source pair must be one of

    x_i=S_i or x_i=S_i+(2d_i-1)m.

Here d_i is the stationary high first carry. These alternatives fix the
local second-carry bits. At critical phases, the neighboring bits must
satisfy the exact compatibility rule. After those local checks, the
whole finite tail enters through one first-carry condition, plus one
second-carry condition only when the final source column is critical
and unchanged.

This determines whether a complete block is emitted, including jumps
that expose several correct pairs together. The proof keeps the actual
tail summary and the shifted pending output digit; it does not choose
independent free carries. It also keeps the source-width condition:
a newly created pair at an exhausted odd center requires its own
central calculation and is not silently treated as a genuine source pair.

The proof also gives a small uniform actual-image realization, at widths
7 to 8 to 9, whose last step changes the exact prefix from one to three.
Its two additions are certified by affine inequalities for every
b=16t+3, t>=3; matching claims require stationary positivity. This
compact family does not assert short-kernel ancestry. The block checker
uses 6,471 complete small radial profiles, 12,641 genuine-cut comparisons,
and 86,672 targeted finite-tail cases.

The existing critical-cut barrier remains valid. A trajectory crossing
that cut must jump over it. The block theorem decides whether a specified
source realizes such a jump, but does not yet exclude all sources reached
from short kernels at the graph horizon.

## 3. Actual image provenance removes summary transitions

The [image-provenance theorem](odd-summary-image-provenance.md) sharpens
the preceding summary relation, which allowed arbitrary source words. Requiring
the source itself to be a Q image imposes additional adjacent-digit
constraints, beyond its six-bit carry summary alone. The new proof
uses those constraints to remove eight of the previous 39 permitted
post-image edges.

The resulting relation has exactly 31 edges, 16 from even-width sources
and 15 from odd-width sources, when source widths range
over their parities. Every remaining edge has a two-step witness for
every base b=16t+3, integer t>=1. Two of the exclusions prevent a second
Q image from having summary 001011, the class that would otherwise
collapse exactly to a power of b. Six exclusions show that an actual
image with summary 000011 can only have successor 000000 or 111100.

After two actual maps, the power-collapse class is absent even as a
source, leaving a necessary graph with 30 edges on twelve parity-labelled
vertices. Exact attainment at that additional predecessor depth is not
asserted. The proof has separate root and theory audits; all 31 uniform
witnesses have certified carries, including one whose certificate splits
at t=1. The author separately checks 91,375 complete radial profiles
and 155 integer witness evaluations.

This is a genuine refinement by one step of history. It is still an
edge relation, not proof that arbitrary compatible edges can be chained
indefinitely. A universal trajectory obstruction requires more history
or a further invariant tied to the short kernels.

## 4. An unbounded classification after the six-map regime

The [eventual early-event theorem](eventual-early-kernel-events.md)
provides a different uniform constraint. For each fixed H, write

    m=2^(H+1)q+r.

The earlier sparse filter's candidate labels become affine functions of
q. Repeated exact column addition preserves that form after a computable
threshold. Every carry choice is proved by linear digit inequalities,
and isolated roots of head-equality tests are explicitly excluded.
Thus early failure and first-head event counts are eventually periodic
in m, with period dividing 2^(H+1).

For H=8 and m=1 modulo eight, all 64 residue classes modulo 512 are
certified. For every m>=41473 the first-event counts depend only on
m modulo 64. The known endpoint fails at map two, and exactly two,
three, or four further labels first fail at map seven. These are
unbounded families, whereas the earlier six-map nonendpoint failures
were confined to small parameters.

No label acquires both reference pairs (b-3,b+4) at any time through
eight in this unbounded range. The proof covers every legal K3 label,
because every possible first-head label lies in the sparse filter.
It does not assume a stationary root exists in the base.

The certificate checks 12,352 affine trajectories and 2,696,128 linear
inequalities, with 37,056 separate whole-integer trajectory controls.
The parameter threshold is sufficient rather than optimal. The bounded
region below the certified tails and the later graph entry horizons
are outside this new classification.

The [separate review](eventual-early-kernel-events-review.md) audits the
label parametrization, carry quotient, threshold rounding, and event-root
exclusion. It reconstructs all 12,352 affine trajectories with a different
quotient choice and proves the residual inequalities directly on their
recorded half-lines, rather than extrapolating from integer samples.
It also checks every candidate at its own threshold and completely
enumerates all 332,008 labels in eight boundary bases, including 330,464
labels outside the sparse candidate sets. An additional mathematical
review independently checks the eventual-periodicity proof and the three
displayed map-seven families.

## 5. What remains

The new image relation eliminates transitions that were possible only
without the claimed history. The block gate specifies exactly which
actual tails permit simultaneous repairs. Short-kernel counterexamples
show that the desired exclusion cannot rely on a universal one-pair
growth assumption. The early-event classification adds a uniform
parameter reduction, but its horizon is fixed.

The remaining task is to combine history, phase, and finite-center
compatibility at the base-dependent entry times. None of the present
finite controls or early-time theorems supplies that final implication.
The broader exploration goal remains active.

## 6. Preservation and integration

The [integration checkpoint](../results/odd_kernel_jump_provenance_verification.json)
preserves 2,457 direct non-overview bindings from the preceding checkpoint.
Only README and the experiment log change among inherited files. The new
proofs, certificates, exploratory records, and independent controls retain
separate authorship and scope. Historical suites and enumeration products
are not rerun or counted as new verification.
