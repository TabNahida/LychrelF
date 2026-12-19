# The remaining two-critical pulse as a one-row carry automaton

## 1. Result and unresolved statement

Assume throughout that b=2m+1>=51 is stationary-positive, that its
stationary radial word S has exactly two critical sites i1<i2, and that
v2(b+5)=2. Thus m=3 modulo four. Put J=i2-2. The previous
[two-critical reset](odd-two-critical-reset.md) proves that the first
two normalized inverse rows reset at J, and isolates the third row as
the remaining obstruction to excluding a fourth entry.

This note replaces that remaining depth-three question by one explicit
one-row automaton. There are three steps, all uniform in the base:

1. Any failure of the third normalized reset at J must come from the
   isolated length-one pulse at the **first** critical site.
2. In the critical-A model, the complete four-column image of the
   frozen eight-state incoming superset is exactly

       row 0 = (0,0,1,f,2m-2+f),
       row 1 = (1,0,e,F,(m-1)/2-e+F),                 (1)

   where f,e,F are independent bits. This is the boundary i1+2.
3. From that boundary through J, row 0 has deterministic first carries
   and emits exactly two possible symbols at each position. It can be
   removed, leaving a single inverse row with a two-symbol output
   alphabet. The resulting automaton is exact for the incoming
   superset (1), including exceptional second-carry columns.

The one-row tail dies before J in each of the 19 independently checked
controls, 12 through 33 phases after i1. **Uniform extinction is not
proved.** In particular, this note does not prove the third reset,
a uniform fourth-entry exclusion, an all-width growth bound, or any
new ordinary reverse-and-add Lychrel number. Nonemptiness of the tail
would also not by itself refute the reset: (1) is a sound incoming
superset, and a surviving outer row might have the correct final
normalized value. No novelty claim is made.

## 2. Why only one earlier pulse matters

Consider a depth-three inverse stack reading the stationary prefix
S[0:J]. Number its rows zero, one, two from the prescribed output
outward, so row zero emits W1, row one emits W2, and row two emits W3.
Write rho=p+e-f for a raw row (a,d,e,f,p).

The prefix-local argument in the frozen two-critical reset gives the
exact row-one height rho_1=r+m*h, with h in {-1,0,1}. At J the height
is zero: J is an equal-carry reference state that is neither critical
nor an endpoint. The [interval proof](odd-interval-pulses.md), Sections
3-4, applies to completed excursions in this prefix. Every nonzero
excursion must pass through a critical P mode before it can return to
zero. There is only one critical site before J. A T continuation cannot
reach another critical site without an intervening equal noncritical
state, where it dies. An unfinished N excursion also cannot reach the
equal state at J.

Consequently W1 on the processed prefix is exactly one of

    S[0:J],  P_first,1[0:J],  P_first,2[0:J].          (2)

Here P_first,ell is the interval word with only the first site's
length-ell interval selected. This classification concerns the **word
emitted by row zero**, not the input emitted by row one. Applying the
same bit-word argument directly to the latter would be invalid.

In the S sector, rows one and two form a two-row inverse of the same
stationary prefix. The frozen two-row reset applies again, giving
rho_2(J)=r_J. In the length-two sector, rows one and two are a twofold
inverse of P_first,2. The frozen first-site window is empty by boundary
i1+5. The critical separation is at least seven, hence i1+5<=J, so
this sector cannot reach J. Every failed third reset must therefore
lie in the remaining depth-two inverse of P_first,1[0:J].

This is a necessary reduction, not an equivalence between nonemptiness
of that product and failure of the reset. Emptying the entire remaining
product is a sufficient, possibly stronger, route to a reset theorem.

## 3. The universal eight-state pulse seed

Complement every digit and carry when the first critical site is D.
The critical-A reference values at boundaries i1-2 through i1+2 are

    r = (7m+3)/4, (m-1)/2, m, 0, 2m-1,
    h = 0,         0,      -1,0, 0.                  (3)

The required output in column j is r_j+r_(j+1)+m*(h_j+h_(j+1)).
Before the first critical site, the noncritical incoming-reset argument
from [the single-critical proof](odd-single-critical-depth.md), Section
3, applies unchanged. No later critical site affects this prefix. Thus
the two inverse rows lie in the following eight-state superset at i1-2:

    ((1,1,0,f,R+f), (1,1,e,F,R-e+F)),
    R=(7m+3)/4,  f,e,F independently in {0,1}.         (4)

Enumerate every raw inverse column, with all target carries A,D,E,F:

    2x=y-p-a-D-e+b*(A+d+E),
    u=x+a-b*A,       v=x+D-b*d,
    low=u+v+e-b*E,   p'=u+v+F-b*f.                  (5)

Require x in [0,2b-2] and p,u,v,low,p' in [0,b-1]. The complete
successive layer sizes from (4) are

    8, 16, 4, 8, 8.                                (6)

The final layer is precisely (1), for every allowed m. The certificate
establishes this by exact affine arithmetic: m=64t+r for each of the
16 residues r=3,7,...,63, with integer t bounded only by m>=25. Every
inequality intersects an integer interval with an optional infinite
upper endpoint. Parity is checked before division by two. Equal affine
states have their domains united exactly. No finite bound on m is used.

The independent checker reconstructs the reference by its recurrence
and solves columns by their sum and difference instead of (5):

    u+v=y-p-e+b*E,   u-v=a-D+b*(d-A).

It compares every affine stack and its full parameter domain, then
compares the final layer with the explicit formula (1). The 16 cases
contain 704 state-domain occurrences. The computed image is exact for
(4); the claim about arbitrary root prefixes remains containment in
that image, because (4) was introduced as an incoming superset.

## 4. Removing the inner row on the noncritical tail

Write t=j-i1 for the relative phase and work in the critical-A model.
At t=2 the stationary reference is B with r=2m-1, whereas the first
row of (1) has first carries (a,d_*)=(0,0). Thus exactly its high first
carry is different from the reference.

Every reference boundary from i1+2 through J is interior:

    1<=r_j<=2m-1.                                   (7)

An endpoint could occur only immediately after a critical site; there
are no intervening critical sites. The normalized inverse-column law
shows inductively that this inner row retains rho=r. Its second carries
are aligned, E=f. A first-carry switch A!=d_* would force u+v=b-1 and
rho' in {0,2m}, contrary to (7). Therefore its first carries obey

    A=d_*,             D=(r_(j+1)-a) mod 2.          (8)

The reference parity identity is r_(j+1)=c_j+d_(j+1) modulo two. Hence
the single discrepancy simply swaps positions at every column:

    t even: (a,d_*)=(c,1-d),
    t odd:  (a,d_*)=(1-c,d).                         (9)

For either choice f in {0,1}, the inner input symbol is

    x=C_j+m*f,
    C_j=(r_(j+1)-a-D)/2+b*d_*.                      (10)

Both choices are legal. Indeed the first-addition digits are

    u=(r_(j+1)+a-D)/2+m*f,
    v=(r_(j+1)-a+D)/2+m*f.

The parity choice in (8) makes these integers. The interior bounds (7)
put them in [0,2m], and also give 0<=x<=4m. The second-addition digits
r_(j+1)+e-f and r_(j+1)-f+F are legal for every e,f,F. The source
pending digit r_j-e+f is legal as well. Thus the previous high second
carry, retained as the next e, introduces no future restriction.

It follows that deleting this inner row is exact **from (1)**: the
remaining raw inverse row may read either member of

    {C_j,C_j+m}                                    (11)

at each phase, independently, while obeying its own full raw carry
relation. Its initial rows are

    (1,0,e,F,(m-1)/2-e+F),  e,F in {0,1}.

Conversely every such outer path can be supplied with an inner path:
choose f from (10) for each read symbol, set the first carries by (8),
and choose each inner F to equal the next desired f. All bounds just
proved are independent of these choices. This is the lifting argument
needed for equality of tail languages, beyond a necessary scalar law.

## 5. The normalized one-row machine and endpoint exceptions

The remaining raw row can be projected to q=(a,d,e,rho), forgetting f
and replacing p by rho=p+e-f. Retain the **whole legal fiber**

    {(a,d,e,f,rho-e+f): f in {0,1}, 0<=rho-e+f<b}.

For any base b>=2 define tau_b to exchange -1 and b and fix every
integer in [0,b-1]. A legal raw column with output y necessarily has

    rho'=tau_b(y-rho).                              (12)

To derive (12), put s=u+v. If E=f, then y-rho=s-(b-1)f=rho'. If
(E,f)=(1,0), digit legality forces s=b-1, giving (y-rho,rho')=(-1,b).
If (E,f)=(0,1), it gives (b,-1). These exhaust the carry pairs. Any
y-rho outside [-1,b] has no edge. Replacing tau by the identity would
lose legitimate exceptional columns.

For a projected source q and required output y, the producer takes
rho' from (12), enumerates legal source f, and sets E=f except at those
two exceptional targets. With s=rho'-E+b*f it solves

    2x=s-a-D+b*(A+d)

for A,D in {0,1}, checking all raw digit ranges. The projected target
is (A,D,E,rho'). Every legal target F is available independently of
the source choice, so each projected edge reaches its **entire** target
fiber. The initial projected rows (1,0,e,(m-1)/2) have complete fibers.
Induction therefore proves exact path lifting for this quotient. The
tail has at most 8(b+2) projected rows per phase, before excluding
empty fibers, and only one normalized integer per row.

The raw independent verifier never uses this quotient arithmetic.
It runs both raw rows, compares the complete projected outer frontier
at every saved tail layer, and checks that the actual inner input
alphabet is exactly (11). Focused tests also compare every projected
inverse edge with raw sum/difference columns in small bases.

## 6. What the remaining integer memory measures

The smaller machine does not make a uniform reset automatic. Put
delta_j=rho_outer,j-r_j. Let z_j=E_outer,j-f_outer,j denote its possible
second-carry switch. Then

    delta_(j+1)+delta_j=x_j-S_j+(b+1)*z_j.            (13)

Using (9)-(10), at an even relative phase t the non-multiple-of-m
part of x-S is 1-2d_j. At the following odd relative phase it is
c_(j+1)+d_(j+2)-1=d_j+d_(j+2)-1. Therefore

    (delta_(j+2)-d_(j+2))-(delta_j-d_j)
      =4d_j-2+2(z_(j+1)-z_j) modulo m.              (14)

Without exceptional switches the residual memory is an accumulated
discrepancy of reference carry bits, moving by +2 or -2 every two
columns. Treating it as a fixed three-valued height is unjustified.
Equation (14) is a consequence of legal paths, not a sufficient
condition for one: first-carry and second-carry legality in the outer
row remain part of the automaton.

Two failed shortcuts are retained. At base 887 the unrestricted
depth-three stationary prefix at equal reference phase 22 has outer
offset 229 as well as zero. Thus a reset at every equal phase after
the first critical site is false. More specifically, in its isolated
first-pulse sector, the outer offset at phase 24 can be -215 or 228;
these differ by m=443 and neither is one of {-m,0,m}. The earlier
arbitrary-third-pending relaxation also survives the critical window,
as documented in the frozen two-critical reset. Neither relaxation
establishes the desired global reset.

## 7. An arithmetic constraint on the half-period

There is a separate uniform constraint that may help control (14):

    d=L/2 = 2 modulo four, hence L=4 modulo eight.     (15)

Here d denotes the half-period, not a carry bit. Put N=2b+7. The two
critical coordinates are opposite units, so in the cyclic subgroup
generated by -2 modulo N, the unique element of order two is -1 and
(-2)^d=-1. The valuation hypothesis gives N=5 modulo eight. Jacobi
symbols therefore give (-2/N)=-1 and (-1/N)=1, and applying them to
(-2)^d=-1 shows that d is even.

If four divided d, then 2^d=-1 modulo every odd prime p dividing N.
The order of 2 modulo p would divide 2d but not d, so its 2-adic
valuation would be v2(d)+1>=3. Since that order divides p-1, every
such p would be 1 modulo eight. Their product with multiplicities
would force N=1 modulo eight, a contradiction. Thus d=2 modulo four.
This argument allows composite N and repeated prime factors. It does
not bound the discrepancy in (14) or prove extinction of the tail.

## 8. Complete finite controls and their role

The controls use the same explicit 19 bases as the preceding package:

    887,1455,1983,2295,2447,2703,2823,3327,3495,4191,
    4247,4727,4911,5463,5847,5927,6015,7743,10047.

For each base, both the producer and independent checker process the
entire isolated-pulse prefix from actual Q roots to i1+2. Every layer
has a saved canonical projected-state digest and cardinality. The full
raw frontier at i1+2 is checked to equal (1), after complementing if
necessary. Every subsequent tail frontier is saved in full and matched
against the separate raw two-row calculation. Each reaches the empty
set strictly before J. The extinction delays from i1 are

    29,18,18,13,12,12,12,13,13,14,
    14,16,33,17,25,18,21,20,14.

These finite controls validate the implementation and offer a focused
target for the next proof. They are neither a census of the bases nor
premises of the uniform seed and exact-tail theorem. The unresolved
task is to prove extinction, or sufficient final normalized-value
control, for (11)-(12) along every qualifying reference tail.

## 9. Reproduction and preservation

```sh
python3 -B scripts/certify_odd_pulse_memory.py
python3 -B scripts/validate_odd_pulse_memory.py
python3 -B -m unittest tests.test_odd_pulse_memory -v
```

The seven new package files preserve all 3650 non-overview bindings in
`results/spatial_reset_checkpoint_verification.json`, SHA-256
`eab7582a57cd3d67a8d9478443d307d19bf8fb244c279df3481cc3f0eaa849ac`.
The written history reduction and lifting arguments are mathematical
proofs using the named frozen prerequisites, not proof-assistant
formalizations. The certificate binds this document, both independent
implementations, tests, and those prerequisites.
