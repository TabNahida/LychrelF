# Prime-Power Families and Finite Temporal Classification

## Abstract

This supplement develops three further results in the investigation of
retained-width reverse-and-add systems. First, an explicit infinite family
of odd bases has exactly two critical sites, an exact stationary root
length, and any prescribed positive dyadic valuation. Existing interval
and center theorems then supply unbounded families of actual two-map
intermediates. Second, the remaining obstruction to a particular
three-row carry reset reduces to an exact one-row automaton initialized
by eight raw states. Its uniform extinction remains open. Third, a
complete base-122 period-ten graph closes the gap between previously
classified temporal periods. Together the classifications exclude
coordinatewise eventually periodic exteriors of every positive period
at most twelve for a hypothetical infinite broad auxiliary orbit from
any finite seed. All results retain the distinction between exterior
carry paths, finite-center realizations, and ordinary Lychrel numbers.

The [earlier paper](carry-structures-research-paper.md) is preserved as
a fixed research checkpoint. This supplement defines the systems and
states the new results independently; the linked topic documents contain
the full derivations, exact certificates, and reproduction instructions.
No claim of mathematical novelty is made.

## 1. The three systems and the central proof obligation

For canonical base-b digits, ordinary reverse-and-add is

    T_b(n)=n+reverse_b(n).

A Lychrel seed never reaches a palindrome. A finite calculation without
a palindrome cannot establish that all future iterates avoid one. The
structural program seeks recurring digit patterns whose carry equations
can be proved for arbitrarily many steps.

It is useful to study retained words (c,n), with 0<=c<b^n and width n
including leading zeros. Let R_n reverse precisely those digits. For
odd bases the auxiliary partial map is

    v=c+R_n(c),
    Q_b(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.         (1)

For base 122 a different broad partial map is

    M=122^n, h=c+R_n(c)+1-M,
    Fhat(c,n)=(113M-1-h-R_n(h),n+1), 0<=h<M.          (2)

Both increase retained width by one when defined. Neither is ordinary
T_b. A radial symbol is the sum of two digits at equal distances from
the outside. An exterior word of L radial symbols describes 2L outside
digits through their sums; the remaining retained center still needs
to satisfy its own exact addition equations.

This distinction is the main proof obligation throughout the work. A
legal exterior path need not have a finite center. Even a finite center
supporting two maps need not support every future map. An infinite
auxiliary trajectory would in turn need a justified embedding before
it could establish ordinary palindrome avoidance.

## 2. An infinite arithmetic family with two critical sites

### 2.1 The modular description

The stationary-ray theorem for (1) uses N=2b+7 and multiplier g=-2.
Stationary positivity is equivalent to absence of 5 from the signed
powers of two modulo N. The stationary root coordinate is w_0=5/2
modulo N. The only critical coordinates are

    4w_A=-3, 4w_D=3 modulo N.                         (3)

The frozen theorem also checks digit legality, so these modular
descriptions represent actual necessary stationary carry paths.

Set, for every integer k>=1,

    N_k=1781^k=13^k*137^k,
    b_k=(N_k-7)/2,
    L_k=204*1781^(k-1).                              (4)

Every b_k is odd and at least 887. Positivity follows from the fixed
divisor 137: the 68th powers of 2 and -1 are one modulo 137, whereas
5^68=-1. Thus 5 cannot be a signed power of two modulo any N_k.

The local arithmetic is

| p | Order of -2 modulo p | Power at that order modulo p^2 | Exponent for 3/5 modulo p |
| --- | ---: | ---: | ---: |
| 13 | 12 | 1+3*13 | 1 |
| 137 | 68 | 1+95*137 | 13 |

The nonzero prime-square coefficients imply, by binomial expansion,
orders 12*13^(k-1) and 68*137^(k-1) at the prime powers. Their gcd is
four and their lcm is L_k. The root 5/2 is a unit, so its exact carry
period is L_k.

Each local cyclic subgroup contains the entire principal-unit kernel.
Therefore the local powers representing 3/5 lift to every prime power.
Their exponents remain one modulo 12 and thirteen modulo 68, hence
agree modulo four. Generalized CRT supplies an exponent e modulo L_k
with g^e=3/5 modulo N_k. The A phase is consequently e-1 modulo L_k:
indeed 4g^(e-1)w_0=10*(3/5)*(-1/2)=-3.

Both local orders have dyadic valuation two. Their half-order powers
are -1, and the ratios of L_k to those orders are odd. It follows that
g^(L_k/2)=-1 modulo N_k. The D phase is the A phase plus L_k/2, reduced
modulo L_k. Both sites occur, and (3) permits no others. Their residues
are A=0 modulo four and D=2 modulo four. The A-labelled site need not
occur first in the linear ordering of phases.

### 2.2 Every positive valuation

Let a=1781. Because a=1+4*445,

    v2(a^n-1)=2+v2(n) for every positive integer n.    (5)

For odd n, the geometric sum leaves valuation two. Each successive
squaring adds one because a^n+1 has valuation one. Hence a generates
all units congruent to one modulo four at each modulus 2^M.

For a prescribed nu>=1, first solve

    a^t=-3 mod 2^(nu+1),  t modulo 2^(nu-1).

Of the two lifts of t modulo 2^nu, choose the one, a_nu, that fails
this congruence at modulus 2^(nu+2). Exactly one does. For every
positive k=a_nu modulo 2^nu,

    v2(b_k+5)=v2((a^k+3)/2)=nu.                      (6)

Conversely (6) forces that class. Its first instances are

| nu | k modulo 2^nu |
| ---: | ---: |
| 1 | 0 modulo 2 |
| 2 | 1 modulo 4 |
| 3 | 3 modulo 8 |
| 4 | 15 modulo 16 |
| 5 | 7 modulo 32 |
| 6 | 55 modulo 64 |

Every class contains infinitely many positive k. Even very large
classes can be computed with modular exponentiation alone; there is
no need to construct the corresponding enormous integer b_k.

### 2.3 What the family realizes

The interval theorem classifies intermediate words P in necessary
chains W -> P -> S by independently choosing an interval length from
0 through nu at each critical site. Since (4) has two sites, it has
exactly (nu+1)^2 distinct intermediates. The finite-center theorem
realizes every selection in an actual two-map trajectory of (1), with
minimum initial retained width

    2L_k + (m*(ell_A+ell_D) mod 2), m=(b_k-1)/2.       (7)

Every nonzero selection has a construction that first reaches S at
time two. When nu=1 all four selections have minimum width 2L_k.
For nu>=2, with E=floor(nu/2)+1 and O=ceil(nu/2), the numbers at
minimum widths 2L_k and 2L_k+1 are E^2+O^2 and 2EO respectively.

Thus arbitrary valuation and unbounded counts of actual finite
intermediates are proved in an explicit two-critical family. This
does not bound arbitrary entry times and does not produce an infinite
finite-center orbit. The complete argument and independently checked
logarithm-lifting algorithm are in [the family proof](odd-prime-power-families.md).

## 3. The remaining carry reset becomes a one-row problem

### 3.1 Isolating the relevant history

Now consider any stationary-positive odd base b=2m+1>=51 with two
critical sites i1<i2 and nu=2. Write J=i2-2. For a raw inverse row
(a,d,e,f,p), use normalized pending value rho=p+e-f.

The preceding two-critical theorem proves that the first two inverse
rows reset at J. The desired extension to a third row remains open.
The interval-mode argument reduces any possible failure to three
histories before J: no pulse, a length-one pulse at i1, or a length-two
pulse there. In the first history the existing two-row reset applies
again. The last history is excluded by a previously proved local
window. Only the isolated length-one pulse can carry the unresolved
memory.

Complementing a D first site to the A model, a complete four-column
calculation from the sound incoming reset superset has layer counts
8,16,4,8,8. At boundary i1+2 its exact image is

    row 0=(0,0,1,f,2m-2+f),
    row 1=(1,0,e,F,(m-1)/2-e+F),                     (8)

with f,e,F independent bits. This is an unbounded calculation over
all m=3 modulo four with m>=25, using exact affine inequalities. It
does not infer an all-base statement from a finite list of bases.

### 3.2 An exact reduction and its outstanding obligation

The reference is interior from i1+2 through J. The first row in (8)
therefore keeps its normalized value r equal to the reference. Its
single first-carry discrepancy swaps positions at each column.
Writing its carries as (a,d_*), the next carries obey

    A=d_*, D=(r_next-a) mod 2.

Its emitted input is precisely one of

    C_j, C_j+m,   C_j=(r_next-a-D)/2+b*d_*.            (9)

Both choices are legal independently at every step. Removing this
row leaves a single inverse row that reads the two-symbol alphabet
(9). Every surviving path of that reduced machine lifts back to an
inner row, so the reduction is exact from the incoming superset (8).

Let tau_b exchange -1 with b and fix 0,...,b-1. The normalized outer
row satisfies

    rho_next=tau_b(y-rho).                           (10)

The endpoint exchange retains exceptional second-carry columns. The
remaining first-carry and digit inequalities are still required;
(10) alone is not a sufficient transition rule. Forgetting only the
high second carry gives at most 8(b+2) normalized states per phase.

The machine becomes empty before J in all 19 complete controls,
between 12 and 33 phases after i1. Uniform extinction is not proved.
The tests also disprove a stronger shortcut: in base 887, an equal
reference phase after the first critical site can still have a
nonzero third-row offset. The unresolved memory cannot be replaced
by a constant three-valued height.

A separate [large-parameter annex](odd-prime-pulse-tail-observations.md)
uses the family (4) at k=1,5,...,101. It advances the local reference
directly, without expanding its complete root word. All 26 sampled
tails become empty, including a base with 1090 bits. This annex is
explicitly producer-only evidence, with no independent raw replay;
it has a 10000-column cap and supplies no additional uniform theorem.

A separate arithmetic lemma gives L/2=2 modulo four throughout this
two-critical, valuation-two class, including composite moduli. Jacobi
symbols first force the half-period to be even; divisibility by four
would force every prime divisor of 2b+7 to be one modulo eight,
contradicting 2b+7=5 modulo eight. This constrains the tail but does
not yet prove its extinction. The exact reduction, discrepancy law,
and failed shortcuts are preserved in [the pulse-memory proof](odd-pulse-memory.md).

## 4. Completing temporal period ten in base 122

### 4.1 Exact exterior representation

For (2), the raw carry equations with input radial sum x are

    u=x+a-122A, v=x+D-122d,
    low=u+v+e-122E, high=u+v+F-122f,
    y=242-low-k.

All displayed intermediate digits must lie in 0,...,121. Normalize
by r=k+e-f and retain (a,d,e,r). The local identity is

    y=242-r-tau_122(r_next).                         (11)

For a fixed normalized row and paired label (x,y), there is at most
one next normalized row and one omitted source f. Every legal target
F is available. This full-target-fiber property proves exact lifting
of finite paths and unique lifting of infinite paired paths. The
relation has 984 normalized rows and 238632 transitions, representing
all 474336 raw columns.

A temporal-period-p spatial vertex is a p-tuple of normalized rows.
An edge uses symbols x_0,...,x_(p-1) with the output of temporal phase
t equal to the input of phase t+1 modulo p. Cyclic rotation of phases
reduces the graph size, provided every edge keeps its complete phase
word and target rotation. This representation is exact at every
positive p; completion of a particular finite reachable graph is a
separate calculation.

### 4.2 Complete graph and return radii

The complete period-ten graph has 176588 vertices and 180090 labelled
edges. A separate raw-column implementation reconstructs exactly the
same binary graph. Its eight live vertices form the stationary cycle

    S=(199,109,129,116,43,133,113,126).

All other vertices have finite remaining path length, at most 100.
The frozen padding rank counts consecutive alternating four-pair
blocks P=(199,109,129,116) and its complement 242-P. Every actual
broad output lies in an exact image language L; this rank is
nonincreasing on defined maps from L.

For an L source of rank r, a ten-map return on its first
4(r+1)+101 radial pairs is impossible when those pairs exist. Such
a long graph path would force r+1 padding blocks. For rank zero a
complete four-column mask calculation gives the stronger radius
102, requiring initial retained width at least 204. The 261 selected
depth-four vertices have remaining rank at most 97.

A hypothetical infinite broad orbit from any finite seed has, after
its first map, a finite rank bound in L. Coordinatewise eventual
ten-periodicity would give a return on the required fixed radius
once the width is large enough, contradicting the finite return
bound. There is no assumption of a common stabilization time for
all radial positions.

Together with the earlier complete graphs, the excluded temporal
periods are now exactly the proved set 1 through 12. Their rank-zero
return radii are as follows; each requires membership in L, rank zero,
and initial width at least twice the displayed radius.

| Period | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Radius | 4 | 4 | 4 | 4 | 30 | 13 | 9 | 6 | 8 | 102 | 8 | 32 |

### 4.3 Two limits of graph interpretation

First, repeated carry rows do not force repeated transition labels.
A doubled period-five row tuple can emit a word of primitive period
ten. One saved vertex has remaining rank four in the period-five
graph but 91 in the period-ten graph. Assigning it the shorter
period's rank would lose legal paths. This supplies a concrete
failure of a tempting period-reduction shortcut.

Second, the radius 102 is sharp for the recorded necessary graph
and four-column mask filter: a certified path of length 101 survives.
No exact image or finite-center acceptance is inferred for that
path. Additional central constraints could improve the realizable
bound. The complete proof and binary format are given in
[the period-ten analysis](base122-period-ten.md).

## 5. Evidence, reproducibility, and the next proof questions

The arithmetic family is an unbounded written proof supported by
small modular certificates. The pulse seed is an exact unbounded
affine calculation; its tail extinction is presently finite evidence.
The base-122 result is a complete finite graph theorem using an
already proved lossless exterior representation and a separate
finite-center rank theorem.

The family checker independently enumerates prime-power logarithm
lifts. The pulse checker solves raw columns by independent arithmetic
and compares complete frontiers. The period-ten checker rebuilds
every graph byte with different column enumeration and traversal,
then checks 1800900 local temporal columns, ranks, rotations, and
witnesses. The [delta checkpoint](../results/prime_pulse_checkpoint_verification.json)
binds these packages and their focused tests while preserving all
3650 non-overview bindings of the passed 1254-test predecessor.
It does not describe those inherited tests as a fresh full-suite run.

The next odd-base question is to control the single-row memory in
(9)-(10) for an arbitrary qualifying reference tail. The arithmetic
family supplies exact two-critical examples at every valuation, but
does not answer that question. The next base-122 question is a
uniform statement over all temporal periods, or a construction using
aperiodic exteriors with actual finite centers. Periods above twelve
remain open, as do broad auxiliary termination and new ordinary
Lychrel existence. These are outstanding mathematical obligations,
not conclusions inferred from the present experiments.
