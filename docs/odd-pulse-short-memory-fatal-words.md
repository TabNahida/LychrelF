# Short-memory fatal words and a four-column extinction region

## Results and scope

This note adds two structural tools for the short-orbit regime.

1. A clearance lemma turns any finite fatal word of the limiting height
   automaton into an exact raw extinction certificate. Its incoming
   memory budget can depend on elapsed time, with no character estimate
   and no large-modulus cutoff.
2. The seed congruence gives a larger four-column fatal interval than
   the previously proved three-column interval. In particular, the
   modulus-17 limiting coset that avoided the earlier region is caught
   by the new one.

Neither result proves that every qualifying odd-root orbit encounters
a fatal word. The new interval and the clearance lemma are sufficient
certificates, retaining arbitrary histories before the window. They do
not establish earlier root-window unreachability, unrestricted auxiliary
termination, or ordinary Lychrel existence.

The frozen baseline is
`results/conductor_pulse_checkpoint_verification.json`, SHA-256
`69ebc8ef9fbbc81bdea6cc2e8d95a8b7d7d2835eb2a73ff9a286c8b88e5c3bc6`.
Only this new package is written; predecessor documents and reports
are not modified or replayed.

## 1. Keep the memory budget proportional to elapsed phase

Use the usual qualifying notation

    b=2m+1, N=4m+9, L=ord_N(-2), P=L/2, J=P-2.

The [all-history cocycle](odd-pulse-critical-root-cocycle.md) gives

    |s_t|<=F(t)=2t-3+4 floor((t-2)/3).             (1)

In particular F is increasing. Every usable even start t<=P-8 has
incoming memory bounded by

    S_L=F(P-8)<5L/3,                              (2)

provided P>=10. The four columns ending at t+4 lie before J-1.
For very short L/N, this is much smaller than the earlier fixed
budget m/16. It holds after arbitrary ordinary and exceptional contacts.

The exact integer lift is

    2rho=2r+s+hm, h odd,
    s'=-s+2epsilon+4z,
    h'=2K+2beta-h+4z,                              (3)

where beta is zero or one, z is the second-carry switch, and

    K=1-3d, epsilon=1-2d                 at even phases,
    K=d-1, epsilon=c+D-1                 at odd phases.

Here |epsilon|<=1. These identities, including boundary contacts,
come from the [lifted-memory proof](odd-pulse-lifted-memory.md).

## 2. An exact clearance lemma for arbitrary finite words

Let a reference window have length k columns, and put
u_j=r_(t+j)/m for j=0,...,k. Define its open cell i_j by

    i_j/2<u_j<(i_j+1)/2, i_j in {0,1,2,3}.

The legal limiting odd-height sets are

    G_0={1,3}, G_1=G_2={-1,1}, G_3={-3,-1}.

Suppose every incoming raw history has |s_t|<=S and, for every j,

    dist(u_j, (1/2)Z)>(S+2j+2)/(2m).              (4)

Start H_0=G_(i_0) and update

    H_(j+1)={2K_j+2beta-h: h in H_j, beta in {0,1}}
             intersect G_(i_(j+1)).               (5)

Then every actual raw path through the window has z=0 on every edge,
|s_(t+j)|<=S+2j, and h_(t+j) in H_j. Consequently H_k empty proves
extinction by t+k. No assumption about the raw carry fibers before the
window is needed.

To prove this, at j=0 the perturbation s/(2m) is too small to change
the legal height set from G_(i_0). It also excludes all four normalized
boundary values -1,0,2m,2m+1. For an edge, temporarily set z=0 in
(3), defining s*=-s+2epsilon and h*=2K+2beta-h. The pre-exchange
difference q=y-rho obeys exactly

    q/m=u_(j+1)+(s_star+h_star*m)/(2m),            (6)

where s_star=s* and h_star=h*.

The bound |s*|<=S+2j+2 and (4) at j+1 imply that q cannot equal
-1,0,2m,2m+1: any such equality would place u_(j+1) within
(S+2(j+1)+2)/(2m) of a half-integer. Every legal difference is
therefore strictly interior. The raw endpoint-exchange law now forces
z=0, and the retained h* lies in exactly G_(i_(j+1)). This proves the
induction and (5). Values outside [-1,2m+1] simply have no raw edge.

This is a necessary overapproximation, not an assertion that every
automaton path is raw realizable. That direction is sufficient for
an extinction certificate.

## 3. Transfer a limiting cylinder with an explicit error bound

The reference recurrence is

    u_(j+1)=2(1+d_j)-2u_j+e_j/m,
    e_j=-c_j-D_j+2d_j, |e_j|<=2.                  (7)

Let v_0=u_0 and v_(j+1)=T(v_j), where
T(v)=2(1+floor(v))-2v. Suppose its limiting itinerary satisfies

    dist(v_j,(1/2)Z)
      >(S+2j+2+4(2^j-1))/(2m),  j=0,...,k.        (8)

Then its cells agree with the exact cells and

    |u_j-v_j|<=2(2^j-1)/m.                        (9)

Inductively, (8) and (9) keep u_j in the same cell as v_j, so
d_j=floor(v_j); (7) then gives the next error by
E_(j+1)<=2E_j+2/m, starting at E_0=0. Solving that recurrence proves
(9). Subtracting this error from (8) gives (4). Thus every limiting
fatal word with the explicit clearance (8) is a valid exact certificate.

This statement is uniform in word length. It also exposes its limit:
the geometric error allowance grows with k. Dropping clearance or
letting k grow while silently keeping that allowance fixed would not
be a valid finite-base argument.

For example, the exact four-column limiting calculation has the
following complete open fatal region in u, for an even start:

    (1/8,5/32), (11/32,3/8), (7/16,23/32),
    (27/32,7/8), (9/8,37/32), (41/32,25/16),
    (13/8,53/32), (59/32,15/8).                   (10)

The companion derives (10) by rational affine cells and the finite
height updates, not floating-point sampling. Its total length is 3/4
inside (0,2). Internal dyadic cell boundaries are excluded when using
(8), even if neighboring open cylinders merge in (10).

One newly fatal itinerary is

    cells:    1 -> 1 -> 1 -> 0 -> 2,
    heights: {-1,1} -> {1} -> {-1} -> {3} -> empty.

It is represented by u_0=45/64, followed by
19/32,13/16,3/8,5/4. The first three columns do not kill it. Section 4
uses the exact congruence to replace the conservative clearance margin
for this extension with a sharper direct integer proof.

## 4. A larger exact interval using a fourth column

Let m=3 modulo four, S>=1, and m>=9S+24. At an even phase suppose
every actual incoming history satisfies |s|<=S, and the reference
through the next four columns belongs to the usable interior segment.
For class A or C, every raw history dies by the fourth column if

    (7m+S-6)/16 <= r <= (23m-S-12)/32.             (11)

For class D or B, replace r by 2m-r. The left part of (11), through
r<=(11m-S-8)/16, is the already proved
[three-column theorem](odd-pulse-robust-interval-union.md). It remains
to prove the extension strip

    (11m-S-8)/16 <= r <= (23m-S-12)/32.            (12)

Write the current first pair as (c,0), c in {0,1}. The seed law gives
s=3 modulo four on every history, regardless of earlier switches.
The next three references are A, A, A, with

    r1=2m-2r-c,
    r2=4r+2c-2m,
    r3=6m-8r-4c.                                 (13)

Indeed r1 and r2 lie strictly between m/2 and m, while 0<r3<m.
The bounds m>=9S+24 imply all these inequalities directly from (12).
The four smaller outputs are

    C0=3m+1-r-c,
    C1=m-1-r1,
    C2=3m+1-r2,
    C3=m-1-r3.                                   (14)

Every legal source height is -1 or 1. For example h>=3 gives
rho>2m+1 because 3m-9S>24, whereas h<=-3 gives rho<-1 because
25m-15S>20. The remaining two source values are strictly interior.
Define

    alpha=(5m+2-4r-2c-s)/2,
    beta =(8r-5m+4c+s-4)/2,
    gamma=(15m+6-16r-8c-s)/2.                     (15)

The first possible differences are alpha,alpha+m,alpha+2m. The exact
bounds are

    (17m-7S+12)/16 <= alpha <= (9m+5S+16)/8,
    m+2 <= alpha <= 2m-1.

Only alpha survives. The next differences are beta-m and beta, and

    (m-3S-16)/4 <= beta <= (3m+3S-12)/8,
    1 <= beta <= m-2.

Only beta survives. The third differences are gamma and gamma+m,
where

    gamma >= (7m-S+8)/4 >= m+2.                   (16)

Thus gamma+m is illegal. Crucially, gamma is even: its numerator is
zero modulo four when m=s=3 modulo four. Therefore gamma cannot
equal the exceptional difference 2m+1. If gamma>2m it is illegal;
otherwise it is the actual next normalized value, including the
ordinary boundary gamma=2m.

From such a gamma, the larger fourth difference is exactly

    C3+m-gamma=(32r+16c+s-23m-8)/2<=-2.           (17)

Both fourth differences are illegal, proving (12). This retains the
ordinary boundary rather than assuming a free-fiber scalar quotient
there. Complementation gives the D/B statement, with s replaced by -s.

The congruence cannot be discarded. Take m=443,S=27,c=0,r=306,s=-19.
This has the wrong seed class s=1 modulo four but otherwise satisfies
(12). A complete raw witness has normalized values

    518 -> 506 -> 105 -> -1 -> 233,
    outputs 1024,611,992,232.

Here gamma=887=2m+1 exchanges to -1 instead of being erased. The
companion records literal raw columns for this failed shortcut. It
is not a reachable seed history.

## 5. A time-dependent four-interval certificate

Put l=ceil((7m+S-6)/16), u=floor((23m-S-12)/32), and define

    F4=[l+2,u+2] union [l+2m+6,u+2m+6]
       union their two antipodes modulo N.        (18)

The intervals are disjoint, and F4=-F4. Their integer size satisfies

    |F4| >= (9m-3S)/8-4
          = (9N-12S-209)/32.                     (19)

This follows because the real interval width in (11) is
(9m-3S)/32 and an inclusive integer interval contains at least that
width minus one points. With S=S_L from (2), the fatal density tends
to at least 9/32 as L/N tends to zero. The preceding three-column
union tended to only 1/4.

The condition m>=9S_L+24 is directly checkable. A simpler sufficient
condition is N>=60L+105, since S_L<5L/3. Under it, any reference
visit to F4 at an even start t<=P-8 proves extinction before J-1.
This is a deterministic orbit certificate, requiring no lower bound
on L or large-N character cutoff.

If a counting estimate is desired, let U4 count units in F4. The
reviewed totient estimate and four-interval inclusion-exclusion give

    U4/phi(N)>=9/32-(12S+209)/(32N)-4/sqrt(N).      (20)

The exact antipodal half-orbit identity still applies. Removing the
last four even phases P-6,P-4,P-2,P costs at most two hits: P and P-2
are outside F4 by the same reference endpoint audit as before. Thus

    (L/4)*U4/phi(N)>2 B_I+2                        (21)

is sufficient, where B_I is a valid nonprincipal interval-character
bound. This optional counting corollary does not force (21) for short
orbits; the direct word certificates are the structural contribution.

## 6. The previous modulus-17 obstruction is removed, but not all obstructions

In the limit S/m -> 0 and m -> infinity, the positive C component
of (18), normalized by N, becomes [7/64,23/128]. The former
limiting counterexample had coset {3,5,12,14} modulo 17. Now

    7/64 < 3/17 < 23/128,
    3/17-7/64=73/1088,
    23/128-3/17=7/2176>0.                         (22)

Equivalently its C reference value u=12/17 lies strictly inside the
new strip, since

    12/17-11/16=5/272,
    23/32-12/17=7/544.

The reflected point 14/17 is caught as well. Thus the earlier
[four-point avoidance construction](odd-pulse-short-orbit-cover-attempt.md)
does not obstruct this larger local theorem. This does not retrospectively
invalidate that construction: its claim concerned the smaller region.

The known antipodal limiting twelve-cycle of denominator 13 still
has no fatal height word when started with its retained occupancy;
its existence already prevents treating all limiting reference words
as mortal. That cycle fails actual odd-root membership and other
qualifying hypotheses. A proof for all qualifying short orbits still
needs their global arithmetic and the actual critical-seed history.
Neither a reduced memory budget nor removal of one counterexample
supplies that missing implication.

## 7. Exact controls

```sh
python3 -B scripts/validate_odd_pulse_short_memory_fatal_words.py
```

The new companion checks the four-column extension on complete raw
fibers with the frozen independent sum/difference column solver, the
invalid-residue raw witness, the finite limiting cell calculation,
selected clearance transfers, and exact interval sizes. It also checks
the new baseline hash before and after. No old suite or broad base scan
is rerun. The unbounded proofs are the algebra and induction above;
bounded raw controls check their endpoint handling.
