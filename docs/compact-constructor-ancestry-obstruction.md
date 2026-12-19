# The compact constructor cannot acquire one more predecessor

The compact two-step family in
[compact-unbounded-critical-jumps.md](compact-unbounded-critical-jumps.md)
gives actual trajectories `X -> Y -> Z`, with an unbounded critical-prefix
jump on the second map. The particular outer radial prefix used for X
has no Q predecessor at all. This remains true after changing its center
or splitting its radial pair sums differently into digits.

This is an obstruction to extending that constructor backwards. It does
not exclude other actual predecessors of a word with Y's prescribed
prefix, nor prove a bound on the possible ancestral depth of that prefix.
In fact the necessary outer carry equations leave a different candidate
prefix, identified below.

## 1. A three-pair inequality for every image

Let `b>=5` be any integer base. Consider the larger image language

    Y=U+R_n(U)+1, retained width w=n+1>=6.

Every actual Q output belongs to this language. Let A0,A1,A2 be the
first three genuine radial pair sums of Y, and put `Delta=A1-A0`.
If

    2<=A0<=b-2,          1<=Delta<=b-4,              (1)

then necessarily

    Delta<=A2<=b+Delta+1.                            (2)

Write the low-first digits as y_i, and the addition carries of the
displayed image representation as k_i. Thus `k_0=1`, the top digit
is `f=k_n in {0,1}`, and `y_0=A0-f`. Under (1), y_0 is strictly
inside the digit range. The shifted mirror identity from
[image provenance](odd-summary-image-provenance.md) gives

    k_1=f,
    y_(w-2)=y_0-1+h,     h=k_(n-1) in {0,1}.

Consequently

    y_1=Delta+f+1-h in [Delta,Delta+2].               (3)

This digit is also strictly interior by (1). Apply the same identity
at index one. Its outgoing carries must agree, so `k_2=h`; writing
`g=k_(n-2)` gives

    y_(w-3)=y_1-f+g=Delta+1-h+g
                     in [Delta,Delta+2].             (4)

The third pair is `A2=y_2+y_(w-3)`. Adding the legal opposite digit
`0<=y_2<=b-1` proves (2). The width guard makes all three pairs
genuine and disjoint. The argument uses actual image carries, not
independent guessed boundary bits.

We will also use (3) before imposing the bounds on Delta: whenever the
first digit is interior, `Delta+2<0` already makes y_1 impossible.

## 2. Uniform exclusion of the compact constructor's radial prefix

Let m be any odd integer at least 11, and `b=2m+1`. No word of
retained width at least six whose first three radial sums are

    A0=(3m-3)/2,
    A1=(3m+7)/2,
    A2=(7m-17)/2                                      (5)

belongs to the larger image language, and hence none is an actual Q
output. Indeed A0 satisfies (1), Delta=5, and

    A2-(b+6)=(3m-31)/2>0,

contradicting (2). These are legal radial pair sums; the obstruction
comes from image provenance, not a digit-range violation of the sums.

For the compact family `nu=24r+9`, `b=5*2^nu-5`, the first three
normalized targets in its constant-second-carry constructor are
`m-3,m+8,m-18`. Its first-carry states are successively `00,00,01,11`.
Substitution into the frozen constructor gives exactly (5). Here
m>=1277, so the uniform exclusion applies. Thus every source built
with those exterior pair sums lacks an immediate predecessor, even
though its next two Q maps are defined and realize the critical jump.

This covers every digit splitting and any center compatible with that
prefix. It is stronger than observing that the particular saved split
has a small penultimate digit. It still does not describe all ways to
realize the same later prefix.

## 3. What an alternative actual predecessor must change

For odd m>=33 and `b=2m+1`, suppose an actual image W has a defined
next Q map whose first three pairs are

    (m-2, 2m+5, 2m-10).                              (6)

These are the first three pairs of the compact intermediate Y. For
any raw path from W to (6), let f_0,f_1,f_2 be its high second-addition
carry bits at the first three outside-in cuts. Then necessarily

    (f_0,f_1,f_2)=(0,1,0),
    (A0,A1,A2)=((m-3)/2,(3m+7)/2,(5m-17)/2)          (7)

for W's first three radial sums. This is a necessary filter only.
It does not assert that this surviving prefix has a compatible center,
an actual predecessor, or an arbitrarily long past.

To derive it, use normalized pending value `rho=pending+e-f`.
The raw column identity is

    rho_next+rho=output+(b+1)*(E-f),  -1<=rho_next<=b.

Starting with rho=1, the outputs in (6) force the next values
`m-3,m+8,m-18`. For m>=33, every nonzero choice of E-f would leave
the allowed range, and all three forced values are strictly inside
`[0,b-1]`. Thus E=f and the first carries have no switch. Parity gives
successive first-carry pairs `00,00,01,11`. The first three source
sums are therefore

    A0=(m-3)/2+m*f_0,
    A1=(m+7)/2+m*f_1,
    A2=(5m-17)/2+m*f_2.                              (8)

The image constraints remove seven of the eight choices:

* If f_1=f_0, Delta=5, but even the smaller A2 exceeds b+6 by
  `(m-31)/2>0`.
* If `(f_0,f_1)=(1,0)`, then `Delta+2=7-m<0`, contradicting (3).
* The remaining pair is `(0,1)`, with Delta=m+5. It satisfies the
  interior conditions (1). If f_2=1, A2 exceeds its bound
  `b+Delta+1=3m+7` by `(m-31)/2>0`.

Only (7) remains. In particular the inherited absence of a
second-carry switch does not require the spatial sequence f_i to be
constant: it says `E_i=f_i`, while the next high carry `F_i=f_(i+1)`
can differ. The constant-one sequence used by the old constructor was
a sufficiency choice, and replacing it by (7) is not a contradiction
of the earlier strip theorem.

## 4. Verification and limits

The verifier certifies the affine inequalities over the full domains
`m=2s+1, s>=5` for (5), and `s>=16` for the seven exclusions in (8).
It separately enumerates bounded complete one-addition image languages
and tests (2), and checks all raw three-column inverse paths in selected
bases. It reads the saved compact witnesses only to confirm their first
three pair sums; no full root cycle or old orbit suite is recomputed.

Run `python3 -B scripts/verify_compact_constructor_ancestry_obstruction.py`.
The [report](../results/compact_constructor_ancestry_obstruction.json)
keeps the uniform arithmetic certificates separate from finite controls.
The result is not a universal third-predecessor exclusion for the
critical prefix, a bound on arbitrary compatible ancestry, or a new
ordinary Lychrel claim.
