# Uniform local exclusions for valuation-three interval lengths two and three

## 1. Result and precise scope

Use the retained-width auxiliary map

    v=c+R_n(c), Q_b(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

Let b=2m+1>=51 be stationary-positive, let S be its primitive stationary
radial root word of L pairs, and assume nu=v2(b+5)=3. Thus m=8t+1
for an integer t>=3. All predecessor relations below are complete
necessary L-pair relations with both exterior roots and unrestricted
terminal carries. They do not impose finite-center closure.

At the first critical site i, orient the reference as critical A by
complementation if necessary. A length-two interval has an empty
twofold predecessor by boundary i+5. A length-three interval has an
empty threefold predecessor by boundary i+3. Consequently:

* With exactly one critical site,

      Pre^2(P2)=empty, Pre^3(P3)=empty.

* With two critical sites i1<i2,

      Pre^2(P_(2,ell2))=empty,
      Pre^3(P_(3,ell2))=empty, for every ell2 in {0,1,2,3}.

The two-critical statement concerns the first interval. It does not
assert a reset at the second site after arbitrary earlier pulse history.
For a single site, every complete four-edge chain into S therefore has
penultimate word S or P1. The remaining length-one branch is essential:
the frozen base-3507 example already has actual first entry at time four.
No uniform entry bound, all-width depth bound, arbitrary auxiliary
termination, or new ordinary Lychrel number is asserted here.

The proof combines the frozen noncritical reset argument with two new
complete affine carry products over the unbounded domain t>=3. A
universal two-row local survivor for P3 is also supplied. It shows why
the same local window cannot replace the three-row P3 argument with
two-row emptiness. Its root reachability and indefinite survival are
not claimed.

## 2. The incoming reset at the first critical site

The [interval theorem](odd-interval-pulses.md) gives the backward reference
before a valuation-three critical A site. Its first equal-carry boundary
is at phase i-3, with

    (c,d)=(0,0), r=k=(m-9)/8=t-1.

This is a legal noncritical state for m>=25. It is not the root A(k=1),
which would require m=17; nor the changed-mode landmark A(k=m-1),
which would require m=-1/7. It is not an endpoint. The complemented
boundary is D(k=(15m+9)/8) and similarly is not D(k=m+1).

Before this boundary, the reference has encountered no critical site.
The endpoints A0 and D(2m) require critical predecessors, while optional
loop coordinates cannot occur on a stationary root cycle. Hence the
source and target ranges of the frozen
[noncritical invariant](odd-noncritical-growth.md) hold on this prefix.
Its unchanged mode reads S and emits the two-symbol alphabet

    T_j={S_j,S_j+(2d_j-1)m}.

A row reading T can enter changed mode, but cannot return to unchanged.
At an equal-carry state, changed mode is possible only at A(k=m-1) or
D(k=m+1). Since neither is the boundary just identified, a complete
row reaching that boundary while reading T must have read S throughout
the preceding prefix. Induction through any inverse stack makes every
row unchanged there, and every row except the outermost must have
emitted S on the preceding prefix.

For an unchanged row, normalized pending value rho=p+e-f equals r.
The frozen identity E=f and the unchanged input formula force current
e=1-c=1 on each nonoutermost row. The outermost e and every current
f can be freely overapproximated. Thus a depth-d stack is contained in
the following 2^(d+1)-element boundary set:

    each row is (0,0,e,f,(m-9)/8-e+f),
    e=1 except in the outermost row; all remaining bits are free.

This is an incoming superset, not an assertion that every stack is
reachable from a full root. Empty continuation from the superset is
the correct implication for excluding all complete predecessors.

## 3. Reference columns and interval outputs

The stationary recurrence gives the following critical-A window.
The reference normalized value is r=k+d-c.

| Phase relative to i | -3 | -2 | -1 | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Class | A | B | C | A | A | B | C | B | C |
| r | (m-9)/8 | (7m+5)/4 | (m-1)/2 | m | 0 | 2m-1 | 4 | 2m-10 | 22 |
| P2 height | 0 | 0 | 1 | -1 | 0 | 0 | 0 | 0 | 0 |
| P3 height | 0 | -1 | 1 | -1 | 0 | 0 | 0 | 0 | 0 |

The output required at column j is

    y_j=r_j+r_(j+1)+m*(h_j+h_(j+1)).

Every indicated reference state is legal for m>=25. In particular the
last C state has pending digit 23<=m. None of the postcritical states
through boundary i+5, or their complements, equals the root A(k=1).
The listed columns therefore occur before the primitive root word ends.

For a row (a,d,e,f,p) and target carry bits (A,D,E,F), the complete raw
column equations are

    2x=y-p-a-D-e+b*(A+d+E),
    u=x+a-bA, v=x+D-bd,
    low=u+v+e-bE, p'=u+v+F-bf.

All carries are bits, x is an integer in [0,2b-2], and p,u,v,low,p'
are digits in [0,b-1]. Every target-bit choice is retained when legal.
The input x of one row is the required output of the next row. No
first-carry alignment or terminal-center condition is added.

## 4. Two exact unbounded products and their terminal contradictions

Substitute m=8t+1, b=16t+3, t>=3. All pending digits are affine in t.
Every digit bound becomes an affine integer inequality and intersects
an exact integer parameter interval; the upper endpoint may be infinite.
Division by two is allowed only when its slope is even; an odd slope
raises an error rather than dropping a parameter class. The two complete
computations pass this guard without any further residue split.

Equal affine stacks have overlapping or adjacent domains merged. Every
complete layer and every domain is saved. The state-domain counts are:

| Product | Complete successive counts, starting at boundary i-3 |
| --- | --- |
| Two rows, P2 | 8,16,24,28,28,26,38,24,0 |
| Three rows, P3 | 16,64,144,280,80,48,0 |

These are counts of affine state/domain records, not counts of states at
one sampled base. In the P3 calculation, additional boundary cases at
m=25 and m=33 explain the larger union counts. For generic residues in
the initial m=256s+r scout, the final nonempty counts were 48,16;
at m=25 the corresponding first count was 76, and m=33 supplied
additional states at both boundaries. The final computation retains all
of them in the single exact parameter domain t>=3.

The final empty transitions have simple digit-gap explanations. The
saved penultimate layers verify these normalized shapes for every domain.

For P2, at boundary i+4 the inner row has first carries (1,0),
second low carry e=0, and rho=2m-10. The next output is 2m+12,
so its next rho is 22. Raw legality forces its input into the next
row to be x=10 or x=m+10. The second row has rho=2m-6, hence
pending digit p>=2m-7. Since m>=25,

    p-x >= (2m-7)-(m+10)=m-17>0.

But output x must equal low+p with low>=0. No second-row edge exists,
which empties the product at boundary i+5.

For P3, at boundary i+2 the inner row has first carries (0,0),
second low carry e=1, and rho=2m-1. The next output is 2m+3,
so its next rho is 4 and its input is x=2 or x=m+2. The second
row has rho=(3m+5)/2, even in the exceptional m=33 domains.
Its pending digit is therefore at least (3m+3)/2. Consequently

    p-x >= (3m+3)/2-(m+2)=(m-1)/2>0.

Again low+p cannot equal x. This empties the three-row product at
boundary i+3. The third row has constrained the earlier frontier;
discarding it before that frontier would lose the normalized second-row
shape on which this contradiction relies.

The normalized next values used here are strict interior values.
The frozen raw normalization forces E=f there. Direct substitution
in the displayed raw equations also gives the two input alternatives;
the checker verifies all of them from the exact column equations.

## 5. Why the second critical interval cannot interfere

If two critical sites occur, the root coordinate is 5/2 modulo
N=4m+9 and a critical coordinate is +/-3/4. Thus a critical visit
forces gcd(3,N)=gcd(5,N)=1. For the distance delta=i2-i1 between
the two opposite critical coordinates one has (-2)^delta=-1 modulo N.
For delta=1,...,7 this would make N divide respectively

    1,5,7,17,31,65,127.

Here N>=109 and N=13 modulo 32. The only possible integer at least
109 in that divisor list is 127, which fails the required residue.
Therefore delta>=8.

A second interval of length at most three first changes output at
column i2-3. It follows that i2-3>=i1+5. The P2 product is empty
on reaching boundary i1+5, before that column is processed, and the
P3 product dies still earlier at i1+3. Hence both first-site exclusions
are independent of the second interval and of all later terminal carries.
This proves the two-critical corollary without assuming a reset after
an uncontrolled first-site pulse.

## 6. A universal two-row P3 local survivor

The following path survives from boundary i-3 through i+5 for every
t>=3, with m=8t+1. In each row, the four-bit string is (a,d,e,f)
and the accompanying expression is the pending digit p.

| Phase | Inner row bits, pending | Outer row bits, pending |
| --- | --- | --- |
| -3 | 0011, t-1 | 0000, t-1 |
| -2 | 0011, 6t+2 | 0100, 10t+3 |
| -1 | 0111, 12t+1 | 1000, 4t-2 |
| 0 | 0111, 0 | 0100, 12t+4 |
| 1 | 1011, 0 | 1000, 12t |
| 2 | 0011, 16t+1 | 0000, 4t+1 |
| 3 | 0010, 3 | 0000, 4t+2 |
| 4 | 0001, 16t-7 | 0000, 4t-6 |
| 5 | 0010, 21 | 0000, 4t+18 |

Its initial state belongs to the reset superset. All sixteen row-columns
obey the raw equations and digit inequalities throughout t>=3; the
certificate saves the full affine path and the independent equation
checker reconstructs every edge over that unbounded interval. Thus
two-row P3 emptiness does not hold on this particular local window.
This is a finite spatial survivor, not a complete-root or infinite-orbit
construction. It does not contradict the three-row exclusion.

## 7. The remaining length-one seeds

Two additional exact products retain the complete P1 seeds at boundary
i+2. From the same reset superset, their full layer counts are

    depth two:   8,16,24,4,8,8;
    depth three: 16,64,144,40,72,48.

Every final state has the full parameter domain t>=3. Write a normalized
row as (a,d,e,rho), deleting its second high bit f while retaining
rho=p+e-f. At depth two the seed is exactly

    inner: (0,0,1,2m-1),
    outer: (0,0,e,(m-1)/2), e in {0,1}.

All independent high-bit lifts f of these rows occur in the raw seed.
The fixed inner state is identical to the one in the frozen
[pulse reduction](odd-pulse-memory.md), Section 4. Its deletion proof
uses only that state and interior reference values, not the valuation-two
congruence of m. Therefore the inner row can be deleted exactly on any
subsequent segment whose reference boundaries satisfy 1<=r<=2m-1.
For a single critical site this covers the remaining word; for two sites
it covers the unchanged prefix before the second interval starts.
The inner first-carry recurrence and its two input symbols are

    A=d, D=(r_next-a) modulo two,
    x=(r_next-a-D)/2+b*d+m*f, f in {0,1}.

For completeness, the corresponding first digits are

    u=(r_next+a-D)/2+m*f, v=(r_next-a+D)/2+m*f.

The parity choice makes them integral. Interior reference values put
u,v in [0,2m] and x in [0,4m]. The second digits r_next+e-f and
r_next-f+F, and source pending digit r-e+f, are legal for every
e,f,F. Thus any remaining outer-row path reading either symbol can be
lifted: choose each inner f to match its read symbol and choose F to
equal the next chosen f. The complete seed permits every initial choice.
This proves equality of tail languages from the reset superset, while
full-root paths remain contained in that superset.

The remaining outer row starts at

    (0,0,e,F,(m-1)/2-e+F), e,F in {0,1},

and obeys the unchanged full raw column relation. It may also use the
whole-fiber normalized machine of the frozen pulse reduction, Section 5,
whose column proof holds for every base. The outer first carries differ
from the valuation-two seed: they are (0,0) here, rather than (1,0).
Reusing the old seed and memory congruence without rederivation would
therefore be invalid. No extinction or quantitative memory bound for
this new one-row tail is asserted.

At depth three the normalized seed is exactly

    row one: (0,0,1,2m-1),
    row two: (0,0,1,(m-1)/2),
    row three: (a,d,e,3*(m+3)/4),
        (a,d) in {(0,1),(1,0),(1,1)}, e in {0,1}.

Again every independent high-bit lift occurs. The first row is fixed;
the second is fixed at this boundary but its normalized value is not
the reference r=2m-1. Future outputs into it depend on the first row's
choice, and a second deletion cannot be inferred from fixed initial
coordinates. Three third-row first-carry branches remain. Any reduction
to a single outer row beyond this boundary needs an additional argument
about the coupled middle row, not merely deletion of two seed entries.

## 8. Verification and preservation

The producer uses the frozen direct-input affine column engine. The new
checker reconstructs reference pending digits from their recurrence and
solves each column independently through first-digit sum and difference:

    u+v=y-p-e+bE, u-v=a-D+b*(d-A).

It uses the frozen independent rational interval arithmetic, never the
new producer or its direct-input engine. It compares every saved affine
stack and parameter domain, checks both terminal normalized forms and
the exact P1 seeds, and replays the universal local survivor. Mutation controls reject an omitted
case, an omitted state, a finite parameter cap, a changed reference, a
false scope extension, and a corrupted survivor. No whole-root census,
historical producer, or historical test suite is rerun.

```sh
python3 -B scripts/certify_odd_valuation_three_local_windows.py
python3 -B scripts/validate_odd_valuation_three_local_windows.py
```

The frozen predecessor is `results/complete_pulse_checkpoint_verification.json`,
SHA256 `25aca0abeb31ec09960bd6fbce0030bcc8f7b2dc361d99b606bebe0c3c4adba5`.
All 2242 direct bindings across 2229 distinct non-overview paths remain
unchanged. This is an exact computer-assisted local theorem with written
reset and scope arguments, not a proof-assistant formalization.
