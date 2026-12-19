# Finite centers for every odd interval word

## 1. Exact realization and minimum width

Let b=2m+1>5 be stationary-positive for the retained-width auxiliary map

    v=c+R_n(c),   Q(c,n)=(v+R_n(v)+1,n+1),   v<b^n.

Let S be its stationary radial word of L pairs. Use the complete interval
family from the frozen [interval theorem](odd-interval-pulses.md): at its
q<=2 critical sites select lengths ell_1,...,ell_q in 0..nu, where
nu=v2(b+5). Write P for the resulting intermediate word and put

    epsilon = m*(ell_1+...+ell_q) mod 2.

Every P is realized by an actual two-map finite Q trajectory

    C -> Y -> Z,

whose first L radial pairs at times one and two are P and S. The minimum
initial retained width of such a realization is exactly

    2L+epsilon.                                             (1)

Every P also has an explicit realization at initial width 2L+1. When
P differs from S, these constructions first enter S at time exactly two.
This is an existence and minimum-width theorem for these specified
two-map realizations. It is not a uniform upper bound on arbitrary first
entry delays, and supplies neither an infinite actual orbit nor an
ordinary Lychrel number. The parity criterion applies to the full
selection of intervals, including both critical sites when q=2.

## 2. Two parity identities

The interval theorem supplies heights h_0,...,h_L with h_0=h_L=0 and

    P_i=S_i+m*(h_i+h_(i+1)).                              (2)

The reference has r_0=r_L=1 and S_i=r_i+r_(i+1). Consequently

    sum_i P_i = sum_i S_i+2m*sum_(i=1)^(L-1) h_i

is even. Since b is odd, the integer represented by any full width-2L
radial word P is even. Every actual Q output is odd: reversal preserves
parity and Q adds one to v+R_n(v).

Now take any complete necessary path X->P. The exact-lift theorem gives
aligned second carries E=f and rho_i=r_i+m*h_i. Its raw input equation is

    2x=rho_next-a-D+b*(A+d+f)-E.

Reduction modulo two and subtraction of the reference identity gives

    (A+D-c_next-d_next)
      = (a+d-c-d_ref)+m*h_next mod 2.                    (3)

The exterior first carries agree with the reference. At the final root
the reference first carries are 00. Summing (3) therefore proves

    a_L+d_L = m*sum_(i=1)^L h_i
            = m*sum_j ell_j = epsilon mod 2.             (4)

This statement does not assume first-carry rigidity. It holds even at
the allowed first-carry switches.

An actual source of width 2L closes after these L pairs only if a_L=d_L
and e_L=f_L. Thus epsilon=0 is necessary. Moreover rho_L=1, so its output
middle digit is p_L=1. This proves the exclusion at width 2L when
epsilon=1, uniformly over all possible paths and centers.

## 3. The universal short boundary obstruction

There is a useful stronger boundary lemma, valid in every stated odd base:

    finite Pre_(2L-1)(Pre(S)) is empty.                   (5)

Here Pre is the necessary length-L prefix predecessor relation, with
both exterior roots and unrestricted terminal carries; finite Pre uses
the exact central equations.

Suppose an actual width-(2L-1) source maps to a full width-2L word Y in
Pre(S). After its L-1 pairs, let z be its middle digit and (a,d,e,f,p)
its carry state. The exact middle equations are

    u=2z+a-bd,   low=2u+e-bf,
    0<=z,u,low<b,   final output pair=low+p.

The [reflection embedding](odd-finite-entry.md) replaces z by a synthetic
pair sum 2z and appends target state (d,a,f,e,low). Both first digits
are u and both second digits are low, so this is a complete legal
necessary path X*->Y. Together with Y->S, the interval theorem makes
Y one of the words (2). It is even by Section 2 but is an actual Q
output, hence odd. This proves (5), including every central digit and
both roots. It does not assert an empty boundary for the whole deeper
backward basin of S.

Any realization in Section 1 has a time-one word containing L pairs,
so its initial width is at least 2L-1. Equation (5) excludes equality.
Together with (4), this establishes the lower bound in (1).

## 4. Closing the constructive interval path

Use the explicit X->P path of Section 5 of the interval theorem. At
every normalized endpoint rho_j=0 it sets f_(j-2),f_(j-1),f_j to one;
at rho_j=2m it sets them to zero; unassigned bits are zero. All columns
and their full digit ranges were proved there over unbounded m>=4.

Its last two normalized values are interior. The last reference states
are C(k=m) and A(k=1), so r_(L-1)=m-1 and r_L=1. An interval cannot
end at either of those states, and a critical site's successor is an
equal-carry endpoint, whereas C(k=m) is unequal. Thus h_(L-1)=h_L=0,
and no endpoint assignment reaches f_(L-1) or f_L. Both are zero.
Since e_L=f_(L-1) and rho_L=1, the constructed terminal state is

    (a,d,0,0,1).                                        (6)

For epsilon=0, (4) gives a=d. Therefore an empty source center closes
exactly, and the actual output has radial description P with middle
digit 1. This proves existence at width 2L.

For every epsilon, append a single source middle digit

    u=epsilon,   z=(u-a+bd)/2.                           (7)

The four possibilities (a,d; z,u) are

    (0,0; 0,0), (0,1; m+1,1),
    (1,0; 0,1), (1,1; m,0).

All are legal digits for m>=4. The middle first digit is u, the middle
second digit is 2u, and the new output pair is

    t=1+2u in {1,3}.                                    (8)

This closes the first actual Q map from initial width 2L+1. Any legal
splitting of X's radial pair sums into digits gives the same additions;
the saved witnesses use low digit min(x,b-1) and high digit x-low.

## 5. Closing the second map and proving exact first entry

For P->S the frozen one-step theorem gives reference first carries.
At the final phase its low second carry is one: the last reference high
first carry is zero and both final heights vanish, so its last encoding
bit is one. Choose final high second carry zero. The resulting terminal
state is

    (0,0,1,0,0).                                        (9)

If the input has middle digit 1, as in the width-2L construction, its
middle equations give first digit 2, second digit 5, and final output
pair 5. Thus the full radial trajectory ends in S followed by pair 5.

If the input has one remaining pair of sum t in {1,3}, as in (8), process
it from (9) with inward first and second carry bits all zero. The first
digits are t,t, the second digits are 2t+1 and 2t, and the even source
center closes. These are legal because 2t+1<=7<b. The final output has
radial pairs S followed by 2t+1, with middle digit 2t. Both actual maps
have now been closed, not just their exterior prefixes.

The constructed X cannot begin with S. On its final prefix edge,
f_(L-1)=0 and rho_L=1, so A=d, D=1-a and the raw input equation gives
x_(L-1)=b*d, either 0 or b. The stationary final symbol is m. These
are different for m>=4. If P differs from S, time one also lacks S,
while time two has it; first entry is therefore exactly two. If P=S,
the constructed trajectory instead first enters at time one.

Equations (5) and (4), together with the constructions in Sections 4-5,
prove the minimum width (1). In particular, when b=3 modulo four the
admissible width-2L selections are precisely those with even total length.

## 6. Unbounded actual interval lengths in an explicit family

For integer r>=0 put

    nu=24r+9,  b=5*2^nu-5,  N=2b+7=5*2^(nu+1)-3.

Then v2(b+5)=nu, b=3 modulo four, and both 7 and 17 divide N. The
signed powers of two modulo 17 are
{1,2,4,8,16,15,13,9}, which exclude 5. The frozen classification
therefore makes b stationary-positive.

Its root coordinate w_0=b+6 satisfies 2w_0=5 modulo N. Critical A has
4w_A=-3, and nu is odd, giving

    4*(-2)^nu*w_0=-5*2^(nu+1)=-3 modulo N.

Thus A lies in the root orbit. Since N=2 modulo five, w_0 is a unit.
For 1<=t<=nu the nonzero integer (-2)^t-1 has absolute value less than
N, so the root period L is greater than nu: A occurs at phase nu.

Critical D has coordinate -w_A. A power of -2 equals -1 modulo 7 only
at exponents 3 modulo 6, and modulo 17 only at exponents 4 modulo 8.
The required parities conflict. Consequently -1 is absent from the
subgroup generated by -2 modulo N. Cancellation of the unit w_A
shows that D is not on the orbit. Hence q=1 exactly.

There are nu+1=24r+10 interval words. Every one is actually realized
at initial width 2L+1, including the maximum length nu=24r+9. Exactly
12r+5 of them, the even lengths including zero, are realizable at
initial width 2L. Every nonzero selection in either construction
first enters S at time two. Actual finite intermediate interval
lengths are therefore unbounded across this explicit base family.
This is still a finite two-map result, with no infinite-survival claim.

The first base is 2555, L=168. Lengths 0,2,4,6,8 have minimum initial
width 336; lengths 1,3,5,7,9 have minimum width 337. No large root cycle
in a subsequent member of the family is enumerated by this package.

## 7. Independent checks and preservation

The certificate uses the already certified complete 662-base interval
census (favorable odd bases through 2001, plus 2555), covering all 955
interval words. It retains every source radial word, full prefix carry
path, chosen center, and all three radial states of each finite witness.
Both source parities are checked whenever the theorem permits them.

The independent validator imports no new producer arithmetic. It binds
the prior complete-language certificate and its successful validation,
reconstructs reference carries from the stationary symbols, checks every
raw column and parity identity, and replays both actual maps using a
separate frozen literal digit routine. Four affine middle-digit cases
and two following-pair cases are checked over all m>=4. The all-width
necessity and infinite-family arguments are the written proofs above;
the finite controls are not substituted for them. No decimal encoding
of a huge integer is needed.

```sh
python3 scripts/certify_odd_interval_centers.py
python3 scripts/validate_odd_interval_centers.py
python3 -m unittest tests.test_odd_interval_centers -v
```

The frozen predecessor is results/spatial_checkpoint_verification.json,
SHA-256 7f795005548805b0668efddf4977f02bd1b93d4664380b85ca289382b26c67d1.
All 3,408 non-overview bindings are preserved. Every package file is new.
