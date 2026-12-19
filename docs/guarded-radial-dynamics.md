# Exact local radial dynamics when neutral carry sums are absent

## Result

For retained-width auxiliary Q, one additional inward radial pair is
sufficient to determine a whole exterior output prefix on an explicit
guarded domain. This is a theorem for every integer base b>=2 and every
interior completion of the prefix. It is not an assumption that a short
kernel trajectory stays inside that domain.

Let x have retained width n>=2k+2. Its k+1 genuine, disjoint outer
radial pairs are A_j=x_j+x_(n-1-j), for 0<=j<=k. A middle digit
must not be doubled to create a fictitious extra pair. Put

    h_j = 1 if A_j>=b, and 0 otherwise.

If A_0>=b, the first sum overflows and Q is undefined. Otherwise the
following conditions are sufficient for the local rule:

1. Every supplied A_j differs from b-1. In particular A_0<=b-2.
2. Define

       U_0=2A_0+h_1,
       U_j=2A_j-2b*h_j+h_(j-1)+h_(j+1), 1<=j<k.

   Every U_j also differs from b-1.

Write F(u)=u-(b-1)[u>=b]. Then Q is defined for every completion,
and its first k radial sums are exactly

    B_0=F(U_0)+1,
    B_j=F(U_j)+F(U_(j-1)), 1<=j<k.                  (1)

The literal digit split of an A_j and every deeper pair or center are
irrelevant under these conditions. A failed neutral guard gives an
uncertified result, not an undefined map. Some such inputs are defined
and others are not; some can be settled by looking farther inward.

## Derivation from the actual carries

An addition column with pair sum a has outgoing carry

    c'=floor((a+c)/b), c in {0,1}.

If a<=b-2, this is zero independently of c. If a>=b, it is one
independently of c. Only a=b-1 propagates the incoming carry unchanged.
These are all cases. Call b-1 the neutral sum.

For the first reversal addition, all supplied pairs are nonneutral.
The low incoming first carry at pair j>=1 is h_(j-1), and its low
outgoing carry is h_j. On the high side, the outgoing carry is also
h_j, while the inward incoming carry is h_(j+1). For the exterior
pair, the low incoming carry is zero and the high outgoing carry is
zero because A_0<=b-2. This last inequality itself guarantees that
the first sum fits retained width n, whatever happens inside.

Adding the two first-sum digits at pair j therefore gives exactly U_j
as defined above. In the second reversal addition the U_j are also
nonneutral. Let g_j=[U_j>=b]. The low outgoing carry is g_j, the
high outgoing carry is g_j, and low incoming carry at j>=1 is
g_(j-1). At the outside the low incoming carry is one, from the +1
in Q's definition.

The output width increases by one. Thus its output pair j>=1 joins
the low digit at old pair j with the high digit at old pair j-1.
Those digits sum to

    U_j+g_(j-1)-b*g_j + U_(j-1)+g_j-b*g_(j-1)
      =F(U_j)+F(U_(j-1)).

For j=0 the high digit is the appended second-sum carry g_0, so
the sum is U_0+1-b*g_0+g_0=F(U_0)+1. This proves (1).
No independent guessing of interior carries is used.

## Exact temporal propagation and the necessary lookahead

Starting with r genuine pairs, each certified application of (1)
consumes one lookahead pair and returns r-1 exact pairs. If all t
successive guards pass, r input pairs determine r-t output pairs at
time t, for every original word of retained width at least 2r having
that prefix. This follows by induction because a defined Q step adds
one retained digit, so the returned prefix continues to consist of
genuine disjoint pairs.

One lookahead pair cannot generally be removed, even within the
guarded domain. For b>=3, compare two legal radial prefixes of length
k+1:

    (0,...,0,0) and (0,...,0,b),

with the first k entries zero in both. All source sums are nonneutral,
both first sums fit, and the computed U sums are zero except that the
last U changes from zero to one. Both second-stage guards pass. The
first k-1 output pairs agree but the k-th output sum increases by one.
When k=1 the respective outer sums are one and two. Legal full words
of width 2k+2 realize these prefixes by splitting the last b as
1+(b-1). Hence k source pairs do not determine k output pairs in
general; k+1 is sufficient under the guards and is sometimes necessary.

This is a finite dependence statement on a specified domain. It must
not be promoted to an unrestricted finite-window evolution. The
[explicit window counterexamples](odd-center-return-higher-modulus-obstructions.md)
show that a neutral carry run of any length can transmit information
from the center to the first output pair, even when retained width,
all outer digits, and the residue modulo b^2-1 are fixed.

## Implementation and verification

The reusable implementation is
[guarded_radial_dynamics.py](../lychrelf/guarded_radial_dynamics.py).
Its result distinguishes `certified`, `first_sum_overflow`, and
`needs_interior`. In the last case it reports which source or first-sum
pair failed the guard. Its multiple-step function stops at the first
uncertified step and returns the last certified prefix, explicitly
without labeling it as the state at the requested final time.

The [six targeted tests](../tests/test_guarded_radial_dynamics.py) cover
complete small retained-word domains, arbitrary interior completions
and exterior splits, necessary lookahead, two-step cones, and defined
neutral counterexamples with different next outer sums. All pass.

Two initial test expectations were corrected during development:
the base-seven prefix (4,10,0) has U_1=6 and is correctly uncertified;
the complete base-three test domain provides no two-step certified cone.
Neither was a failure of the local formula. The latter test now checks
every four-pair source radial word in base five against full additions.
Preserving these details distinguishes a conservative guard failure
from a claimed dynamical obstruction.

```sh
python3 -B -m unittest tests.test_guarded_radial_dynamics -v
```

The [independent review](guarded-radial-dynamics-review.md) checks the
carry proof, width conditions, implementation, and supplementary exact
controls. The local rule alone does not prove that K3 or K4 centers
cannot acquire S, that any whole return graph is acyclic, or that any
ordinary reverse-and-add trajectory is Lychrel.
