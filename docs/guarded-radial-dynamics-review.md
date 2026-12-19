# Independent review of guarded radial dynamics

The [local theorem](guarded-radial-dynamics.md),
[implementation](../lychrelf/guarded_radial_dynamics.py), and six targeted
tests pass independent mathematical and source review. The formula is
valid in every integer base b>=2, including even bases. Its guards are
sufficient conditions; a failed guard is an unknown result and does not
imply that Q is undefined.

## Carry derivation and the width boundary

Let r=k+1>=2 input radial pairs be supplied, and require retained width
n>=2r. This guarantees that every supplied pair consists of two distinct
digits, even in the smallest permitted width. A middle digit cannot be
doubled and supplied as a fictitious pair. The API cannot check this
geometric condition from sums alone, so it is an explicit caller premise.

For a column sum a and incoming bit c, the outgoing carry is
floor((a+c)/b). If a<=b-2 it is zero for both c; if a>=b it is
one for both c. Only a=b-1 depends on c. Consequently a nonneutral
radial pair fixes outgoing first carries on both sides to
h_j=[A_j>=b], independently of its literal digit split.

If A_0>=b, the highest first-addition column necessarily overflows.
If A_0<=b-2, the highest column never overflows, regardless of the
carry arriving from the interior. This proves that every completion
has a defined Q step in the certified case.

Write v_j and v_(n-1-j) for the first-sum digits. At the low side,
incoming first carry is zero when j=0 and h_(j-1) when j>=1.
At the high side it is h_(j+1), which is why one inward lookahead
pair is required. Both outgoing carries at pair j are h_j. Thus

    v_j+v_(n-1-j)=2A_j-2b*h_j+h_(j-1)+h_(j+1)

for j>=1, with the exterior exception U_0=2A_0+h_1. This holds
also when n=2k+2: the last lookahead pair is still genuine, and its
nonneutral column fixes the needed outward carry regardless of how
the two central first-addition columns interact.

Under the second guard, define g_j=[U_j>=b]. These fix second
outgoing carries. The output width is n+1, so its pair j>=1 joins
the low digit belonging to old pair j to the high digit belonging to
old pair j-1. Their values are respectively

    U_j+g_(j-1)-b*g_j,
    U_(j-1)+g_j-b*g_(j-1).

Their sum is F(U_j)+F(U_(j-1)). For pair zero, the low incoming
carry is the prescribed increment one and the new highest digit is
g_0. Their sum is F(U_0)+1. This recovers exactly the implementation
without treating opposing column carries as independent guesses.

## Scope of unknown results and temporal cones

`needs_interior` means this guard did not certify the requested prefix.
It does not assert that extra interior information is logically necessary
for that particular input: a more detailed argument can sometimes settle
a neutral case from the already supplied pairs. It certainly does not
mean overflow. The tests correctly include both defined and undefined
completions among neutral cases, and defined completions with different
next exterior symbols.

Starting with r genuine pairs, a certified step returns r-1 genuine
pairs and increases retained width by one. Therefore the width premise
continues to hold at every subsequent certified step. Induction proves
the t-step claim for every original interior completion. Supplying at
least t+1 pairs guarantees that every attempted step still has two input
pairs and that at least one final pair can be returned.

The multiple-step function stops on the first unknown or overflowing
result. Its returned prefix is the last certified state, not a state
at the originally requested final time. The source and tests preserve
this distinction. The stated lookahead counterexample is valid for
b>=3; the all-base theorem does not depend on extending that particular
necessity example to base two.

## Independent controls and conclusion

The [review checker](../scripts/review_guarded_radial_dynamics.py) uses
whole-integer addition and explicit fixed-width integer reversal, whereas
the author's tests use digit carry loops. It exhausts all three-pair
radial prefixes in bases 2,3,4,5,7,11, realizes two opposite extreme
digit splits, and checks interior widths zero, one, two, and four.
Repeated identical realized words are removed. Every certification and
every claimed first-sum overflow is compared with literal arithmetic;
unknown cases are recorded without treating them as failures.

Separate controls verify complete small temporal prefix families and a
three-step family in base eleven, including odd-width interior completions.
They check exact output prefixes after every certified step and the
last-prefix return contract at every stop. The
[report](../results/guarded_radial_dynamics_review.json) records exact
counts and hashes of all reviewed files.

No mathematical or implementation discrepancy was found. The all-parameter
claim rests on the carry proof above; the bounded controls support it.
The guard is compatible with the generic finite-window counterexamples,
which encounter neutral sums. It does not establish that K3 or K4
trajectories stay in this guarded domain, nor exclude their stationary
entry or prove an actual return graph acyclic.
