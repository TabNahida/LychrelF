# Independent review of centered and exact-memory odd-root windows

## Verdict and division of review

The centered-compatibility theorem in
[Odd-root windows compatible with the actual centered memory band](odd-root-centered-compatibility.md)
is correct with its stated local scope. Section 9 of
[A character bound for formal pulse memory](odd-pulse-character-bound.md)
correctly strengthens it to exact formal-memory agreement, using
the formal-memory estimate proved in that note's Sections 1-8.
Those analytic sections passed the separate
[independent analytic review](odd-pulse-character-bound-review.md).
No mathematical correction to Section 9 or to the centered construction
is required by the checks below.

The exact-memory statement is that every prescribed finite radius has
infinitely many qualifying 6661-power reference cycles admitting a
complete local raw path with s=s^0 and Z=0. It does not construct a
path from the critical seed to that window. This distinction is essential
and is maintained in both the proofs and the associated reports.

Both packages have been audited at the exact final hashes below.
The final analytic update changed review-status metadata only; its
mathematical argument is unchanged.

## 1. Root parity, exponent class, and phase placement

The frozen family certificate has p=6661, ord_p(-2)=2220, and
(-2)^1560=3/5 modulo p. The nonzero lifting coefficient supplies the
order 2220*p^(k-1), including the subgroup of principal units. Thus the
lifted exponent of 3/5 remains even. The critical-A phase measured from
the positive root is that exponent minus one and is odd. The root
phase measured from critical A is therefore odd as well; adding the
even half-period P preserves this parity for the other signed root.

Because p=1+4*1665 with 1665 odd, p has exact order 2^W modulo
2^(W+2). Its powers exhaust the residues one modulo four. Consequently
for every W>=2 there is one class k modulo 2^W with

    p^k=21 modulo 2^(W+2).

Reducing this equation modulo sixteen gives k=1 modulo four, because
p=5 modulo sixteen and 21=5 modulo sixteen. Thus m=(p^k-9)/4 is
three modulo 2^W, as required by the frozen backward construction.
The class contains arbitrarily large positive exponents, so all finite
lower bounds on N and m can be imposed simultaneously. Neither proof
needs a bounded algorithm to locate the root phase at such exponents.

The frozen distance argument also applies to the signed root actually
inside the first critical half-arc. At distance h from a critical
endpoint, clearing the powers of two gives a nonzero integer of
magnitude at most 10*2^h+3 divisible by N. Nonzero follows directly
from the unequal odd factors three and five; it is not a presumed
genericity condition. Hence N>10*2^H+3 places the root more than H
columns from both ends. The choices H=4W+6 in the centered proof and
H=2W+3 in Section 9 put the entire radius-W window inside the usable
interior reference segment through J=P-2. The first also supplies the
stronger phase inequality used in its absolute-memory check.

## 2. Congruence and alternating translation

At an odd signed-root phase t=2n+3, with root sign epsilon, the exact
formal formula is

    s_t^0=-4n+8*ell(floor(3*4^n/N))+3*epsilon.

Orienting to the positive root gives S_0^0=epsilon*s_t^0=3 modulo
four. The frozen positive-root local memory has s_0^*=-1, in the same
class. Therefore delta=S_0^0+1 is a multiple of four. Its normalized
translation delta/2 is an integer, and the odd height can remain fixed.

For either the clipped or exact-centered choice of delta,

    s_j=s_j^*+(-1)^j*delta,
    rho_j=rho_j^*+(-1)^j*delta/2

preserves the lift 2rho=2r+s+hm. The added terms cancel in every
neighboring scalar sum. They also preserve the switch-free affine
memory recurrence because its homogeneous part is s'=-s. Both facts
hold in forward and backward directions. Complementation negates the
reference coefficient in that recurrence, so the same reasoning applies
to the oriented negative root and can be undone afterward.

The raw-lifting step is valid once all normalized values remain strictly
interior: the frozen interior-fiber theorem supplies each selected
column from any available source first pair and preserves the required
second-carry fibers. It is unnecessary to assume that a quotient
remains exact after any earlier boundary, since no such earlier history
is part of this local construction.

## 3. Centered compatibility and its constants

Put K=floor((t-W-2)/3), lambda=(S_0^0+1)/4, and let q be -lambda
clipped to [-K,K]. The proof's choice delta=4(lambda+q) gives

    s_0=S_0^0+4q,
    |delta|=max(0,|S_0^0+1|-4K),
    s_j-S_j^0=4*(-1)^j*q.

The last identity holds throughout the window by the reversible
recurrence. Since its smallest phase is t-W, |q|<=K proves the
centered bound at every phase, not only at the root. It assigns a
locally consistent correction annotation; it does not generate its
pre-window switches.

The floor inequality K>=(t-W-4)/3 and |s_t^0|<=2t-3 give

    |delta|<=(2/3)t+(4/3)W+10/3
            <=740u+(4W+2)/3,
    E=|delta|/2<=370u+(2W+1)/3.

The exact clearance computation is

    m/4-W-9/2-[370u+(2W+1)/3]
      =(2223u-80W-259)/48.

The condition 2223u>=80W+259 therefore suffices. The frozen backward
range [m/2-W-7/2,7m/4+W+7/2] becomes a subset of
[m/4+1,2m-1] after any such translation.

The claimed forward range is also valid. Write x_j=5*2^(j-1).
The size assumption implies x_j<=m/8 and W+3/2<=m/8. For odd j the
normalized value is m/2-x_j+j+3/2, lying in [3m/8,5m/8]. For
even j>=2 it is m/2+x_j-j-3/2; x_j>=j+2 and x_j<=m/8 imply the
same bounds. The root value (m+1)/2 lies there as well. Adding a
translation of magnitude at most m/4 keeps this half-window within
[m/8,7m/8], hence strictly interior.

Finally,

    |s_j|<=(2/3)t+(10/3)W+13/3 <=2(t-W)-3

is equivalent in its second step to 4t>=16W+22. The imposed
t>4W+6 is stronger. Thus the older absolute memory estimate is
preserved at every phase, including the left endpoint.

## 4. Exact formal-memory matching in Section 9

The analytic estimate used here is |s_t^0|<N/72+3 for N>=2^96.
Setting delta=S_0^0+1, with no clipping correction, gives

    E=|delta|/2<N/144+2.

The exact remaining margin is

    m/4-W-9/2-(N/144+2)
      =N/18-W-113/16
      =(8N-144W-1017)/144.

The condition 8N>=144W+1017 is sufficient, and the strict inequality
for E leaves positive slack even at equality. All previous backward
and forward clearance arguments remain applicable. The window is
therefore a complete legal interior raw path.

Its root memory now equals the oriented exact formal value. The common
switch-free recurrence forces equality at every phase in both
directions. After undoing orientation, s_(t+j)=s_(t+j)^0 and
Z_(t+j)=0 for all |j|<=W. The formal linear bound also holds at each
of these phases, since the entire window lies in the usable half-arc.

All four inequalities in Section 9 can hold on arbitrarily large
members of the same dyadic exponent class. There is no conflict between
the congruence selecting the local backward shape and the size cutoff
used by the analytic estimate. This proves the stated infinitude,
conditional only on the separately reviewed analytic estimate.

## 5. Direct audit of the centered report

The report contains three radius-two local paths in base 3327, with
root phase t=661 and root corrections 0,-50,50. The audit independently
formed B=floor(3*4^329/6661) and counted odd base-four digits by
extracting the even-position binary bits. The count is 164, and

    -4*329+8*164+3=-1.

The modular coordinate -3*(-2)^659 is 5/2 modulo 6661, verifying
the stated positive root. Each reported layer was checked for legal
pending digit, strict interior rho, lift equation, correction parity,
centered radius, absolute memory bound, and reference-coordinate
identity. At each of the twelve reported edges, the raw digits were
reconstructed directly from the saved input symbol and the two raw
rows; every digit inequality and both addition equations hold, and
every second-carry switch is zero. Both formal and translated memories
obey the appropriate one-column recurrence.

The checks covered all fifteen saved layers and twelve columns. They
did not call the producer's main function, rewrite its report, or
replay a root-to-seed frontier. Both rational clearance identities
were checked exactly. All eight centered-report source hashes and all
eight then-current analytic-report source hashes matched their files.
The eight final analytic bindings were checked again after its review
metadata update and also matched.

The frozen pulse-memory document lists base 3327 as its eighth control
and gives the corresponding extinction delay thirteen. Its use in the
centered note is therefore accurate: that archived incoming-superset
tail is already empty well before the local window at phases 659-663.
This review retains the result as archived evidence and does not claim
to have repeated that historical computation.

## 6. Evidence boundaries

The exact-center theorem establishes arbitrarily large finite local
windows, not a single infinite path at a fixed modulus. Neither an
assigned Z=0 nor local absence of switches demonstrates that a seed
history reaches the window. A stronger upper bound on switch count
alone cannot reject a zero-correction local path, but a constraint on
reachable occupancies or another global obstruction still can. Thus
these local results remain consistent with a future global extinction
theorem for the same family.

No ordinary reverse-and-add claim follows. All statements concern the
retained-width auxiliary pulse reduction and its local raw columns.

## 7. Exact source bindings

The centered proof and its report are fixed at the following SHA-256
values. The checkpoint also remained unchanged during this audit.

| Source | SHA-256 |
| --- | --- |
| docs/odd-root-centered-compatibility.md | 50abaa3457b323b8c0f3ecfb73a028880ea7f0788a3c88d7197735af8b1eab17 |
| scripts/validate_odd_root_centered_compatibility.py | b938d71d800b306405f7e540944053bd0fc48772a85e243ef1d48b0a4744c7e9 |
| results/odd_root_centered_compatibility.json | 46ab6fa8640e549630084e23afbe1123716f2d08ece4a5d0b5cdc9a889237db4 |
| docs/odd-pulse-root-window.md | d883fd09a4eeb211f777f44f994f4b9be8265e6404935370abfdf164529125d6 |
| docs/odd-pulse-critical-root-cocycle.md | 2706822cce1a59d07c9d948f5694cd476a4f80547d29e29011afbf40dc44df4e |
| lychrelf/odd_pulse_root_window.py | d87ab53ef76591d2dbf12795fd01e91326b073465f6b349582f90f18194fc57a |
| scripts/validate_odd_single_critical_depth.py | b2403d50b9e5f1271b5fa4086ebf1f4d25840b2644f92925d125e92cfb5b5d0c |
| results/odd_pulse_critical_root_cocycle.json | 1dc13cd24766aab3ceed2feeddfcf908b180f3c4fe7566f60b9f6ccfe6e80362 |
| docs/odd-pulse-memory.md | 3d0f25dae4b42c0760672de0a9bb828a8198b4f1e7a710c0f151f0935ee934dc |
| docs/odd-pulse-scalar-projection.md | af8fdcc8f326c659c0984a0532e81dfb038e1c4ac5823d0ccecb51c5fb59d5fa |
| results/root_window_checkpoint_verification.json | 9c498b82c2fe2c9840716b75820343c7bc33fe669e498ea101708c5fdbd1d80e |

The final analytic package has these additional bindings:

| Source | SHA-256 |
| --- | --- |
| docs/odd-pulse-character-bound.md | a616cfca59772f58a2d5581cbceb61db031e3ee0db7f1cee6862e0e260c31f8b |
| scripts/validate_odd_pulse_character_bound.py | 480e9ce8739154b06a33a21b3e4a530b92506ddd182338a458d10e6ec62cfbe3 |
| results/odd_pulse_character_bound.json | 64adee339d051898c42948621794bf35d05be9b5ce70fdad5cac6eee263b1e67 |

The mathematical and provenance verdicts for the reviewed local-window
packages are complete. The separate global-extinction developments do
not alter these local statements or their seed-reachability limitations.
