# An all-base growth obstruction for noncritical odd Q rays

**English** · [简体中文](odd-noncritical-growth.zh-CN.md) · [Topic index](topics.md)

## 1. The theorem and the retained-width setting

Let b=2m+1 be an odd base. Suppose five is absent from the signed
powers of two modulo N=2b+7, so the stationary auxiliary Q root word S
exists. Suppose additionally that

    3 is not in 5 H_N,   H_N={+2^j,-2^j modulo N: j>=0}.

Then, at every finite retained width and every time t>=2,

    Q^t(C) begins S^k  =>  initial_width(C)>=2*len(S)*k.       (1)

Consequently no finite-width S growth cycle exists, including cycles
that mix different return lengths. Every q-block return factors into
q one-block returns, as in the frozen temporal-stripping theorem.
This is now an all-base conditional theorem, without a maximum base,
word width, time, or stationary period. In particular it applies to
**every base b=9 modulo 10**.

Here Q(c,n)=(s+R_n(s)+1,n+1), s=c+R_n(c)<b^n, and leading zeros are
retained. This is not ordinary reverse-and-add. The result excludes
one stationary growth architecture; it does not prove termination of
all Q orbits or establish a new ordinary Lychrel number.

This note supplies uniform proofs of the four finite carry premises in
[the earlier odd-base growth theorem](odd-auxiliary-growth.md). That
proof and its 49 certified cases remain frozen. The predecessor for
this new investigation is `results/transport_checkpoint_verification.json`,
SHA-256 `26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6`.
Its 1,212 non-overview bindings must remain unchanged.

## 2. Narrowing the reference stationary states

The frozen stationary classification uses four ordinary reference
classes, with state `(c,d,1-c,1-d,k)`:

| Class | c,d | Pending digit k on a noncritical root cycle |
| --- | --- | --- |
| A | 0,0 | 1 through m-1 |
| B | 0,1 | m through 2m-1 |
| C | 1,0 | 1 through m |
| D | 1,1 | m+1 through 2m-1 |

Here are the reasons for every removed endpoint. The critical second
sum occurs exactly at A(k=m) and D(k=m), excluded by the hypothesis
`3 not in 5H_N`. The states C(k=0) and B(k=2m) are the optional-loop
coordinates; a root orbit would encounter a trap before either, as
proved in the stationary classification. A(k=0) has the unique
ordinary predecessor A(k=m), and D(k=2m) has the unique ordinary
predecessor D(k=m). A noncritical cycle therefore cannot include those
endpoints either. No other endpoints are removed.

For completeness, b=3 and b=7 have no stationary Q root cycle: five
belongs to the respective signed-power sets modulo 13 and 21. Base
five does have a root cycle but is critical, since 3=5*4 modulo 17.
Thus every base satisfying this note's hypotheses has m>=4.

If the next reference state's first two carries are `(d,d')`, its
symbol and pending digit are

    s=b(1+d)-k-1-d',
    k'=b(1+d)-2k-1+c-2d'.                                (2)

These follow directly from the stationary column equations. Both
source and target satisfy the table. The alternative product symbol
in the previous proof is

    a=s+(2d-1)m,       T_i={s,a}.                         (3)

Indeed $`s<b-1`$ when $d=0$ and $`s>b-1`$ when $d=1$. These alternatives are legal
radial sums. The reference cycle starts at A(k=1) and its last source
state is C(k=m); its last symbol is m and the last T set is {0,m}.

For the endpoint check behind legality, d=0 gives s<=2m-1. The only
apparent s<m case in the source ranges is C(k=m),d'=1, but (2) then
gives k'=-1, outside the target range. Thus s>=m and s-m>=0. For d=1,
s>=2m+1. The only apparent s>3m case is B(k=m),d'=0, which gives
k'=2m+1 outside class C. Therefore s+m<=4m=2b-2. This verifies the
full product alphabet rather than assuming it from a finite census.

## 3. The normalized pending quantity

For an arbitrary inverse carry path, use state `(u,v,e,f,p)` and put

    rho=p+e-f.

Write the source pair sum as x, the next carries as `(U,V,E,F)`, and
the first-sum digits as z,Z. The local equations are

    z=x+u-bU,           Z=x+V-bv,
    l=z+Z+e-bE,         p'=z+Z+F-bf,
    y=l+p.

All carries are bits and z,Z,l,p,p' are legal base-b digits. Eliminating
the intermediate digits gives the exact identity

    rho'+rho=y+(b+1)(E-f),       rho'=p'+E-F.             (4)

For the reference stationary path define r=k+d-c. By (2),

    r'+r=s.                                              (5)

Thus the complicated inverse transducer can be studied through the
single difference rho-r, along with its first carry bits. This is the
normalization that makes the all-base proof finite.

## 4. Two invariant modes for a T-output path

At each reference state `(c,d,k)`, every inverse Q-root path reading
the product alphabet T belongs to one of the following modes.

**Unchanged mode:** Every output symbol read so far equals its S
symbol. Its first carries are `(u,v)=(c,d)` and

    rho=r.

The second carries e,f remain arbitrary bits subject to legality of
p=r-e+f.

**Changed mode:** Some earlier or current output uses the other T
symbol. Its first carries may be any pair of bits and

    rho=r+Delta(c,d),
    Delta(c,d)=m+2-2c-(b+1)d.                             (6)

Thus Delta is `m+2,-m,m,-m-2` in classes A,B,C,D respectively.
There are two additional restrictions:

    in A: k=m-1;     in D: k=m+1.                        (7)

They force p=b-1,e=1,f=0 in A and p=0,e=0,f=1 in D.
There is no extra pending-digit restriction in B or C beyond legality.

This is an overapproximation of reachable states, deliberately allowing
all first carry bits in the changed mode. It avoids imposing unproved
reachability conditions. At a Q root, both possible terminal carries
are in the unchanged mode relative to A(k=1).

The key local lemma states that every legal edge emitting either symbol
in (3) preserves this classification. An unchanged source followed by
s remains unchanged; using a changes it to the changed mode. A changed
source remains changed for either output choice. In the unchanged-to-
unchanged case, its input pair sum is also in {s,a}.

The lemma is a finite all-parameter carry calculation, independently
checkable using the exact integer method in Section 6. All source and
target reference states obey Section 2; no particular root-cycle length
is assumed. The symbolic calculation must prove (6), both first-carry
conditions in the unchanged mode, the endpoint restrictions (7), and
the input-alphabet assertion. Merely checking the rho recurrence (4)
would leave those obligations unproved.

## 5. Closing all four stripping premises

For an inverse path reading exactly S, the unchanged mode persists.
Its input symbols belong to T. At the final reference A(k=1), it has
first carries `(0,0)` and pending digit `p=1-e+f`. These are precisely
the four merging boundaries from the frozen proof. This proves
premises one and two uniformly.

For an inverse path reading any word in T, changed mode is impossible
at the final A(k=1): (7) would require 1=m-1, contradicting m>=4.
Therefore every such Q-image prefix equals S. This proves premise three,
without a bound on the number of symbols or on b.

One central boundary remains. A source of width `2L-1`, L=len(S), has
one middle digit x after the first L-1 pairs. Its reference state is
C(k=m). For either invariant mode, enumerate its actual carries and
require exact central closure:

    z=2x+u-bv,       l=2z+e-bf,
    0<=x,z,l<b,     l+p in {0,m}.                         (8)

All 80 parity/mode/carry/output choices are inconsistent for every
integer m>=4. Section 6 checks these inequalities without sampling m.
Shorter sources cannot fit L output pairs. This proves premise four.

The existing center calculation now applies: a source emitting S has
residual center Q(c), or Q(c)+b^n-1. A defined next step merges the
shifted center with Q(c). Backward S persistence and repeated stripping
then prove (1), the bound on accumulated growth blocks, and the
factorization of longer returns. These are consequences of the exact
center identities, not of a bounded growth search.

For b=9 modulo 10, five divides N=2b+7. Signed powers of two are units
modulo N, whereas five is not; hence the stationary ray exists. Every
member of 5H_N is zero modulo five and cannot equal three, so the
noncritical condition also holds. This yields the stated infinite
arithmetic progression of all-width growth obstructions.

## 6. Exact integer verification without a base cutoff

The implementation is [odd_noncritical_growth.py](../lychrelf/odd_noncritical_growth.py).
It splits m by parity, writing m=2h+r, r in {0,1}. Each column choice
eliminates the input sum:

    2x=y-p-u-V-e+b(U+v+E).                               (9)

The h and k coefficients on the right are even; an odd constant rules
out the entire parity class. Otherwise every quantity is an integer
affine expression in h,k. Digit bounds, reference ranges, and endpoint
restrictions are linear integer inequalities. Each possible violation
of the local lemma becomes another such system; inequalities x!=s
and x!=a are expanded into their four sign cases.

For a system `A_i h+B_i k+C_i>=0`, choose L divisible by every nonzero
B_i and write h=L*t+r. Each lower or upper bound on k is then an exact
integer affine function of t, using ceiling for lower bounds and floor
for upper bounds. Requiring every lower bound to be at most every
upper bound leaves an integer interval for t. The system is feasible
exactly when some residue yields a nonempty interval. The method
allows unbounded intervals and returns a witness whenever one exists;
it never restricts the base to a numerical maximum.

The completed symbolic calculation checks 5,120 complete local cases, of which
338 have an integer witness, refutes 15,232 invariant-violation systems
and 2,048 input-alphabet-violation systems, and excludes all 80 exact
central closures. Written reasoning supplies the connection between
the parameter ranges, the invariant induction, and temporal stripping.
The [independent checker](../scripts/validate_odd_noncritical_growth.py)
rebuilds every carry case from the raw column equations. It uses the
opposite elimination order: split k by the coefficients of h and
eliminate h. It agrees on every feasible and infeasible local case,
checks each saved feasible witness, and independently excludes every
forbidden successor and exact middle closure. No producer arithmetic
or producer elimination routine is imported. A separate mathematical
review checked the parameter endpoints, initialization, local-case
completeness, both integer elimination formulas, and temporal stripping;
no missing hypothesis was found.

As separate numerical controls, complete image-prefix layers are rebuilt
in all 284 noncritical positive odd bases through 1,001: 211,885 layer
states and 463,367 edges. These controls check the invariant along
actual root words; the unbounded conclusion comes from the parameter
calculation and induction, not from this base range.

Thirteen tests include exhaustive bounded integer-box comparisons for
both solvers, systems feasible over the reals but not over integers,
unbounded and negative parameter domains, and witnesses above 10^50.
They also reject missing or duplicate carry cases, false witnesses,
omitted central closures, and removal of the essential endpoint
restrictions. The independent full parameter check is a positive test.

Reproduce from the repository root:

```sh
python3 scripts/certify_odd_noncritical_growth.py
python3 scripts/validate_odd_noncritical_growth.py
python3 -m unittest tests.test_odd_noncritical_growth
```

The [certificate](../results/odd_noncritical_growth_certificate.json.gz)
binds the proof, implementations, tests, and frozen predecessor. The
[independent report](../results/odd_noncritical_growth_validation.json)
records both symbolic and numerical scopes. The written passage from
the local invariant to temporal stripping is not claimed to be a
proof-assistant formalization.

## 7. Failed intermediate invariants and scope

Keeping only the offset table (6) is insufficient. Without the A and
D endpoint restrictions, an abstract changed A(k=1) state in base nine
can emit s and reach a forbidden offset in B. This state is not supplied
by an actual noncritical root path; the overapproximation was too wide.
Adding (7) closes the local induction.

Concretely, at m=4, reference A(k=1) has s=6 and next reference B(k=4).
The overly broad changed state `(0,0,1,0,6)` permits the edge with input
4, output 6, and next state `(0,0,1,0,8)`. Its next normalized offset
is +4 instead of the required -4. Restriction (7) excludes this source.

Conversely, restricting changed first carries to only those observed in
a small base census is unnecessarily narrow. An abstract B state in
base nine has a valid successor D with first carries `(0,0)`, absent
from that empirical set. Allowing all four first-carry pairs in changed
mode retains a provable overapproximation while still excluding the
final and central closures. Both failed proposals were discarded before
claiming the theorem.

For that second failure, take m=4, reference B(k=5), and actual changed
state `(0,0,0,1,3)`. Input 4 and output 11 lead to `(0,0,0,1,0)` at
reference D(k=5). This is a legal changed state with normalized offset
-6; excluding its first-carry pair merely because it was absent from
the sampled actual layers would invalidate a local closure argument.

The critical cases, including base five, remain outside this invariant.
The literal base-five backward-persistence counterexample is unchanged.
This theorem does not classify all stationary growth languages, all Q
trajectories, or ordinary reverse-and-add dynamics. It makes no novelty
claim.
