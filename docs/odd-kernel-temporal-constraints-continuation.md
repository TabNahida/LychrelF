# Image languages, exact defect repair, and sparse early kernel events

## New constraints on actual time evolution

The preceding [center-interface continuation](odd-center-interface-research-continuation.md)
classified exact spatial carry summaries but proved that they do not
evolve by a deterministic time rule. This continuation supplies three
complementary temporal constraints: an exact set-valued successor
relation, a necessary-and-sufficient repair gate for the first defect
in a stationary prefix, and sparse parameter filters for all early
events in the K3 family.

The results concern the retained-width auxiliary map

    v=x+R_n(x)<b^n, Q_b(x,n)=(v+R_n(v)+1,n+1).

They do not establish a new ordinary Lychrel construction, arbitrary
Q termination, or the universal absence of short-kernel stationary
returns. In particular, an abstract summary path is not an actual
trajectory, and an early-event horizon is not a graph return horizon.

## 1. An exact successor relation for carry summaries

For b=16t+3, t>=1, the [successor-language theorem](odd-summary-successor-language.md)
proves that every Q image has one of six summaries at odd retained
width, or seven at even retained width. In the established bit order
(epsilon0,eta00,eta01,epsilon1,eta10,eta11), these are

    J_odd={000000,000011,011000,011011,100100,111100},
    J_even=J_odd union {001011}.

The proof uses actual image restrictions: every incremented symmetrized
image is odd, its outside pair sum is at most b, and at odd output
width its value is one modulo b+1. Combining those conditions with the
complete spatial classification rules out the remaining tables.

The full relation between a positive-width source summary and its next
defined Q summary has exactly 20 edges across even source widths and 24
across odd source widths. Every edge has an explicit affine digit
witness for every t>=1. Exact slope and endpoint inequalities certify
the carry choices over the whole unbounded parameter range.

Some rows have much stronger consequences than mere membership:

* A source with summary 001011 maps exactly to b^w, where w is its
  retained width; the successor summary is 000000.
* Summaries 011000, 011001, 011100 force successor 100100, which has no
  further defined Q map. The last of those sources maps to 2b^w-1.
* Summary 000011 cannot succeed itself and cannot map to 001011.
* Summary 000001 maps exactly to b^w-1-b^(w-1). Its successor is 011011
  at source width one and 111100 at every larger permitted odd width.

Restricting to the image alphabet produces a necessary graph with 13
parity-labelled vertices and 39 edges. The graph still has infinite
abstract paths, including alternating-parity 000000 paths. The theorem
does not assert that every edge of this induced graph has a preceding
Q-image witness, or that compatible edges can be realized by one
fixed source. It is a sound new filter, not a completed orbit model.

The checker certifies all 44 affine witness families, 91,375 complete
small radial profiles, and 308 additional witness controls. A distinct
[review](odd-summary-successor-language-review.md) audits the universal
exclusions and witness methodology, with 2,128 independent radial-profile
controls and 220 additional witness checks.

## 2. A precise gate for repairing the first stationary defect

Let S be any positive odd-base stationary root, repeated as necessary.
Suppose a source has p correct exterior pairs and then a genuine first
defective pair x!=S_p. Let I be the remaining tail after that pair,
and let the stationary raw state at phase p have low and high first
carry bits a,d. Write D* for the next stationary high first carry,
and m=(b-1)/2.

The [repair theorem](stationary-defect-repair-gate.md) gives an exact
iff condition for the next output to have at least p+1 correct pairs:

    the preceding stationary second-sum phase is not critical;
    x=S_p+(2d-1)m;
    epsilon_d(I)=D*.

The first condition is vacuous at p=0. The source pair must therefore
be the unique alternative obtained by adding or subtracting exactly
(b-1)/2, and its actual tail first carry must agree with the specified
stationary bit. The second carry of I does not enter the final test.
The proof explicitly resolves first-neutral and second-neutral cases;
it is not an extension of the earlier guarded rule by assumption.

This explains the observed base-515 repair values 255, 776, 247, 791, 217
at the first five phases. It also supplies a real phase obstruction:
if a first defect occurs immediately after a critical phase, it cannot
be repaired in a step retaining the entire preceding prefix.

The obstruction also covers an exhausted center: a source with exactly
the critical-cut prefix cannot grow beyond it even when only a middle
digit remains. In that case the newly exposed pair is even, while the
required stationary pair is odd.

This obstruction does not imply that growth is limited to one pair per
step. A previously constructed base-515 long-center witness has actual
matching lengths 0, 12, 120 at consecutive widths 241, 242, 243. Thus an
actual Q image can jump from 12 to 120 matching pairs, crossing the
critical barrier at 14. It refutes any universal jump bound below 108;
it does not by itself prove that jump sizes are unbounded. The witness
is not asserted to be reachable from a K3 or K4 kernel.

The repair verifier checks 8,969,984 formal
carry cases, 2,239,200 attainable cases, 43,644 exact spatial comparisons,
and 2,238 independent integer controls. All 12 growth events in the
482 frozen trajectory steps satisfy the gate. These finite checks
support the independently audited proof; they do not replace it.
The remaining problem is to constrain such jumps from the particular
short-kernel ancestry.

## 3. Sparse early-event labels for every K3 parameter

Take any odd m>=3, b=2m+1, and

    K3(T)=2T(b+1)+1, width3, T=1,3,...,2m-1.

This arithmetic result does not require a stationary root. Here
"head acquisition" means that the numerical outside sum becomes b-3.
The [independently reviewed proof](odd-kernel-early-labels-review.md)
starts from the exact head recurrence

    A_(i+1)=2A_i+q_i mod2m, q_i in {0,1,2}.

Initially A_0=2T+1 mod2m. The actual first K3 carry proves q_0>=1,
although later zero noise is possible. After t defined maps,

    A_t=2^t(2T+1)+R_t mod2m,
    2^(t-1)<=R_t<=2^(t+1)-2.

The necessary parameter sets are therefore consecutive modular images

    T=-1/2-2^(-t)e modm.

For first failure at map t+1>=3, use
2^(t-2)<=e<=2^t-1. For head acquisition at time t>=2, use
2^(t-2)+1<=e<=2^t. Doubling e nests each earlier-time set in the
next one. The first map is always defined and never acquires the head;
the sole possible map-two failure label is 2m-1.

Consequently the complete event filters through H have exact sizes

    first failure, H>=3: min(m,3*2^(H-3));
    head acquisition, H>=2: min(m,3*2^(H-2)).

Membership is necessary only. Literal evaluation of every candidate
decides the named early event for every label in that base; all omitted
labels are covered by the theorem, not by random sampling. The reusable
[implementation](../lychrelf/odd_kernel_early_labels.py) returns an
iterator and detects saturation without constructing enormous powers
when H itself is huge.

For H>=3, the union of both filters is exactly the consecutive interval

    2^(H-2)<=e<=2^H

at denominator 2^H, hence has size min(m,3*2^(H-2)+1). At that common
denominator, the failure interval becomes the even integers from
2^(H-2) through 2^H-2, while the head interval contains every integer
from 2^(H-2)+1 through 2^H. Before reduction modulo m, the failure
filter therefore adds just the lower endpoint, corresponding to
T=-3/4 modm. Thus H=12 requires at most 3073 literal trajectories
to determine both events in a base, regardless of the size of m.

## 4. Complete early screens in very large bases

The [screen producer](../scripts/certify_odd_kernel_early_labels.py)
evaluates 14 bases through 12 maps, using 22,550 distinct labels and 270,162
map attempts. It uses the older whole-integer Q engine. Among the large
instances, each row below needs exactly 3073 evaluated labels:

| m | Exact first failures by 12 | Exact labels acquiring head b-3 by 12 |
| --- | ---: | ---: |
| 8*10^30+1 | 26 | 90 |
| 8*10^30+9 | 5 | 5 |
| 8*10^30+17 | 12 | 4 |

These counts are complete for every one of the m legal K3 parameters
in each displayed base. All other labels have neither event through 12.
They are not complete graph-return computations: root existence and
root length are not checked for those huge bases, and no later-time
claim is inferred. The [report](../results/odd_kernel_early_label_screens.json)
saves every actual early failure and first head acquisition.

An initial draft of the producer and test compared the older radial
API's list return with a tuple, making its head checks vacuous. Root
inspection caught this before integration. Both comparisons were
corrected, the records were regenerated, and a positive control now
requires m=17, T=3 to acquire the head at time 2. The independent review
extracts low and high digits directly from integers, avoiding that API
comparison. No theorem or candidate-generator formula changed.

## 5. Why a fixed burn-in cannot remove the arithmetic fixed label

When gcd(3,m)=1, the D4 arithmetic permutation always fixes the label
T_0 satisfying 3T_0+1=0 modm. Substitution into the candidate congruence
gives 3e+2^(t-1)=0 modm. Its positive size yields uniform bounds:

    m>7*2^(H-2)-3 implies the first H maps are all defined, H>=3;
    m>7*2^(H-1) implies no head acquisition through H, H>=2.

The first two maps are always defined as well. Hence any fixed early
failure horizon leaves this arithmetic fixed label alive for sufficiently
large admissible m. This rules out a proposed fixed-burn-in route to
universal cycle exclusion. It does not create a cycle or prevent a
base-dependent horizon, a phase argument, or the full return target
from excluding that label.

The independent early-label review checks 3,168 exact candidate-set
comparisons, 16,641 complete small kernels, and 345 selected fixed-label
traces, including large parameters through 32 maps. Five new unit tests
cover all small event sets, the positive head sentinel, cardinality and
nesting, insufficient candidates, and huge-horizon saturation.

## 6. Integration and remaining requirement

The [integration checkpoint](../results/odd_kernel_temporal_constraints_verification.json)
preserves 2,437 direct non-overview bindings from the preceding checkpoint.
Only README and the experiment log are updated among inherited files.
New proof, finite algebra, literal controls, and implementation tests
are recorded separately; historical products and test suites are not
replayed.

The successor alphabet and exact repair gate are constraints on actual
one-step behavior. The early-label filter is a complete reduction for a
specified short horizon. None yet propagates all short-kernel provenance
to the much later graph entry time. The next requirement is a restricted
multi-step language or phase-dependent constraint that prevents the
specific large prefix jumps needed for a return. The broad research
goal remains active.
