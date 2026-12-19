# Dyadic interval pulses in every stationary-positive odd base

## 1. Exact intermediate words, including bases equal to three modulo four

For retained width n, including leading zeros, use

    v=c+R_n(c),   Q(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

Let b=2m+1>5 be stationary-positive for this auxiliary map, let S be its
stationary radial root word of L pairs, and let q<=2 count its critical
reference sites. Set

    nu = v2(b+5),       u=(b+5)/2^nu.

For the necessary length-L prefix relation, with all terminal carries
allowed, the possible intermediate words in complete chains

    W2 -> W1 -> S

form a set of exactly

    (nu+1)^q.                                             (1)

This proves a uniform structural classification in the previously open
congruence class b=3 modulo 4. It also recovers the frozen 2^q pulse
classification when b=1 modulo 4, since then nu=1.

At a critical site i give the sign sigma=-1 for class A and +1 for
class D. Independently choose a length ell in {0,...,nu}. Length zero
means no change. For ell>0 put

    h_j=sigma*(-1)^(i-j),   i-ell+1<=j<=i,
    h_j=0 otherwise,        W1_j=S_j+m*(h_j+h_(j+1)).       (2)

Combine these disjoint intervals across the q sites. Formula (2) gives
all and only the possible intermediates. Inside an interval the adjacent
heights cancel: only positions i-ell and i change. Each chosen interval
therefore changes two symbols, and a complete word changes at most four.
The pair-count L can be large, while the exact family has at most
(1+floor(log2(b+5)))^2 members.

Examples are 16 words in base 51 (nu=3,q=2), 25 in base 75 (nu=4,q=2),
three in base 767 (nu=2,q=1), and ten in base 2555 (nu=9,q=1).
The 2555 example rules out extrapolating the observed six-phase interval
bound from the controls through 2001; no assertion of unbounded realized
nu across stationary-positive critical bases is needed here.

The relation remains a necessary prefix relation. The constructed W2
paths have valid raw columns, but no finite center is closed. This
classification does not supply a uniform temporal entry bound, an actual
finite growth cycle, arbitrary Q termination, or an ordinary Lychrel
number. No novelty claim is made.

## 2. Frozen prerequisites and the normalized height

The [one-step theorem](odd-stationary-preimages.md) writes

    W1_j=S_j+m*(beta_j+d_j-1),    beta_j in {0,1}.

At a critical A, beta_i=1 requires both neighboring bits to be one;
at critical D, beta_i=0 requires both to be zero. All these triples
are internal to S. Write the stationary state as
(c,d,1-c,1-d,k), put r=k+d-c, and denote its next first carries by
(d,d'). The exact reference recurrence is

    k'=b*(1+d)-2k-1+c-2d',     r+r'=S_j.                (3)

The [three-height theorem](odd-repeated-preimage-strips.md) and
[exact-lift theorem](odd-live-preimage-strips.md) prove, for every
complete second-predecessor path in b>5,

    h_0=0,       h_(j+1)=beta_j+d_j-1-h_j,
    h_j in {-1,0,1},     rho_j=r_j+m*h_j,              (4)

with no second-addition carry switch. Here rho=p+e-f for inverse
carry state (a,d_*,e,f,p). The sharper range 0<=rho<=2m follows from
aligned second carries, as proved in the frozen pulse note.

The stationary reference ranges are

    A: 0<=k<=m,     B: m<=k<=2m-2,
    C: 2<=k<=m,     D: m<=k<=2m.

The initial and final reference state is A(k=1). Stationary-positive
bases above five have b>=9, so m>=4. No first-carry rigidity is assumed:
that assertion is false as a general replacement for the odd-m case.

## 3. Four modes, without an even-m assumption

The recurrence and range in (4) give the following exhaustive modes
on a reachable path:

| Mode | Reference state and height |
| --- | --- |
| U | Any class, h=0 |
| N | B with h=-1, or C with h=+1 |
| P | Critical A(k=m) with h=-1, or critical D(k=m) with h=+1 |
| T | A(k=0) with h=+1, or D(k=2m) with h=-1 |

From U a nonzero next height is 2d-1. At an unequal next reference
class this is N; at an equal class the allowed normalized range forces
r'=m, giving P. From N the height bound forces the next height to be
the opposite sign, again N or P. From P, equation (3) gives the same
reference class at its endpoint k'=0 or 2m, and the next mode is U or T.
From T, the next height cannot be zero; equation (3) and m>=4 force N.
These local claims do not require first-carry agreement with the reference.

In particular, any nonzero excursion begins with an alternating run of
N states, possibly of length zero, and reaches P before it can return
to U. A T excursion could apparently continue through another N run.
Excluding that apparent continuation requires the exact backward
reference arithmetic in the next section. Merely copying the even-m
argument that N never reaches P would be incorrect.

## 4. The backward run has exactly nu-1 unequal states

Suppose there is a critical A site i. Working backwards along its
reference orbit, the consecutive unequal states at distance j are

    j odd:  C, k=(b+5)/2^(j+1)-1,
    j even: B, k=b-(b+5)/2^(j+1).                       (5)

For critical D, complement both first carries and replace k by 2m-k.
Equation (3) proves (5) by induction: a target unequal state has an
unequal predecessor exactly when its k is odd. If its k is even, its
predecessor has equal carries. Since b+5=2^nu*u with u odd, there are
exactly nu-1 consecutive unequal predecessors. At distance nu the
predecessor is equal. For critical A it is

    nu odd:  A, k=(u-3)/2;
    nu even: D, k=b+(1-u)/2,                            (6)

with the complemented formulas for critical D. These statements also
cover nu=1: the unequal run is empty.

The value u=1 would put (6) outside its legal reference interval.
The value u=3 is also impossible. A critical root orbit has gcd(3,N)
=gcd(5,N), where N=2b+7, so both gcds are one. But u=3 would make
N=2^(nu+1)*3-3 divisible by three. Consequently u>=5 whenever a
critical site exists. Formula (6) is therefore an equal-carry state
that is neither an endpoint nor another critical state. The latter
also follows from its explicit value, or from the fact that critical
successors are endpoints. The root A(k=1) is equal and not critical,
so this backward run never crosses the root boundary.

A T state is itself an equal-carry endpoint. If its subsequent N run
could reach another critical P without an intervening equal state,
that endpoint would be the equal predecessor immediately before the
critical site's maximal unequal run. This contradicts (6), which
never gives an endpoint. The N run must therefore die at a noncritical
equal state. It cannot survive through the final A(k=1) state either.
Thus no complete accepted path contains T.

Every nonzero interval now consists of a suffix of the nu-1 unequal
states before a critical site, followed by that critical P itself,
and then U. Its length is any member of {1,...,nu}. This proves
necessity of (2), including its initial and final zero heights.

## 5. A compatible necessary path for every interval selection

The interval choices are independent. Their support lies after an
equal noncritical state and before the following critical endpoint,
so different supports do not overlap. At a selected critical A,
beta_i=0; at a selected critical D, beta_i=1. The respective critical
triple imposes no restriction. At an unselected critical site p, the heights at p-1,p,p+1,p+2 are
all zero. Another interval cannot cross the critical phase p or include
its equal-carry successor p+1. It cannot begin at p+2 after that endpoint,
since this would put the endpoint immediately before a maximal unequal
run ending at a critical site, contrary to Section 4. It also cannot
end at p-1, since the predecessor of a critical site is not critical.
Thus beta_(p-1),beta_p,beta_(p+1) are the stationary bits. Hence the one-step theorem
gives W1->S for every word (2).

Here is a direct construction of W2->W1, valid for both parities of m.
Let rho_j=r_j+m*h_j. Every rho lies in [0,2m]. Its endpoint values
can occur only at a selected critical site and/or at the immediately
following reference endpoint. Critical A produces zero endpoints;
critical D produces 2m endpoints. Unequal N states have strict interior
normalized values. All other reference phases are interior.

Choose second high carry bits f_0,...,f_L as follows. For every phase j
with rho_j=0, assign value one to f_(j-2),f_(j-1),f_j at valid indices.
For every phase j with rho_j=2m assign those bits zero. Set unassigned
bits to zero. The assignments never conflict: opposing critical sites
are at least five phases apart, and each endpoint cluster occupies its
critical site and successor. To see that separation, their modular
coordinates obey 4w=+/-3 and w'=-2w modulo N, with 3 a unit. A distance
1,2,3,4 would require N to divide respectively 1,5,7,17. But N>=25.
The same reasoning covers the circular distance. The first target
phase is interior: it has reference B, r_1=2m-3, and its possible
heights are zero or -1; m>=4 excludes either endpoint.

Start at either legal Q root determined by f_0:

    (a_0,d_0,e_0,f_0,p_0)=(0,0,1,f_0,f_0).

At phase j, with current first carries (a,d_*), set

    A=d_*,   D=(rho_(j+1)-a) mod 2,
    E=f_j,   F=f_(j+1),
    x=(rho_(j+1)-a-D+2b*d_*+(b-1)*f_j)/2.             (7)

The next state is (A,D,E,F,rho_(j+1)-f_j+F). The numerator is even.
The first-addition digits are

    u=(rho_(j+1)+a-D)/2+m*f_j,
    v=(rho_(j+1)-a+D)/2+m*f_j,                        (8)

and the two second-addition digits are

    low=rho_(j+1)+e_j-f_j,
    pending'=rho_(j+1)-f_j+F.                        (9)

At an interior target, arbitrary second bits keep these digits legal,
and 0<=x<=4m. At a zero target the assignment gives e_j=f_j=F=1;
at a 2m target it gives e_j=f_j=F=0. Direct substitution in (7)-(9)
again gives all digit bounds and 0<=x<=4m, for every first carry pair.
The first target is interior, so its special initial e_0=1 is harmless.
Every later e_j equals f_(j-1), as required by the assignment.

Induction supplies a complete legal raw-column path. Its emitted pair
sum is low+p_j=rho_(j+1)+rho_j=W1_j. This proves sufficiency without
assuming a finite center or choosing a first-carry switch. Different
length choices give different heights, and (4) recovers the heights
uniquely from W1 and h_0=0. Thus the words are distinct and (1) follows.

## 6. Failed generalizations and the remaining temporal problem

The isolated-pulse description from b=1 modulo 4 does not extend to
b=3 modulo 4. Base 51 already admits intervals of lengths two and
three; base 75 admits length four. For instance the base-51 critical
D site i=9 permits heights (+1,-1,+1) at phases 7,8,9. The resulting
W1 changes positions 6 and 9 and is supplied with a complete W2 path
in the certificate. These are necessary paths, not new literal finite
entry witnesses. The frozen actual six-map base-51 and three-map
base-767 delays remain separate evidence about finite centers.

A first-carry alignment argument cannot be imported from even m:
for odd m the parity term m*h changes the next first-carry bit. The
construction above deliberately allows that bit to differ. Conversely,
checking just cardinalities of projected languages would not identify
the interval formula: the controls compare complete canonical languages
and replay every constructed carry path.

A bounded producer-only scout checked double predecessors of these
explicit words at bases 51, 75, 767, and 2555. In base 51 only length
choices (0,1) and (0,3), ordered by critical phase, had nonempty
double-predecessor languages; each contained 592,705,486,848 words.
In base 767 only the isolated length-one pulse survived, with
147,573,952,589,676,412,928 words. Bases 75 and 2555 had none. This
scout is not a new independently certified temporal theorem. It warns
against explaining the odd-m temporal exceptions solely by longer
intervals: an isolated pulse is already a surviving candidate. Reproduce
the bounded scout without enumerating its individual words:

```sh
python3 - <<'PYSCOUT'
import sys
sys.setrecursionlimit(30000)
from lychrelf.odd_interval_pulses import interval_patterns
from lychrelf.critical_odd_growth import LanguageDAG
for base in (51, 75, 767, 2555):
    dag = LanguageDAG(base)
    surviving = []
    for row in interval_patterns(base)['patterns']:
        if not any(row['interval_lengths']):
            continue
        root = dag.singleton(row['intermediate_word'])
        root = dag.preimage(dag.preimage(root))
        if root:
            surviving.append((row['interval_lengths'], dag.count(root)))
    print(base, surviving)
    for name in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
        getattr(LanguageDAG, name).cache_clear()
PYSCOUT
```

The formula reduces the first intermediate layer of any deeper chain
to an explicit family of at most (nu+1)^2 sparse words. It does not
show their double-predecessor languages empty, and the known base-51
and base-767 exceptions prohibit a blanket third-layer emptiness claim.
The next temporal analysis can start with these two-defect words and
track their separation ell, rather than a general one-step bit word.

## 7. Independent checks and reproduction

The producer and checker solve 32 mode systems and 72 construction
systems over unbounded integers m>=4 and k. There are 758 excluded
violation systems. They use separate exact integer-elimination engines;
no upper limit on m or k is imposed. The global backward-run,
completion, separation, and distinctness arguments are written above,
not replaced by those local checks or by a proof assistant.

Finite controls cover 662 bases: every stationary-positive odd base from
9 through 2001 and the targeted base 2555. There are 78 critical bases.
They retain 955 exact projected words with constructive predecessor paths
and 154,997 canonical projected-language nodes. The producer projects the aligned
second-predecessor NFA. The independent checker rebuilds the full
second-predecessor NFA from raw sum/difference columns, retaining all
terminal carries, and projects it independently. It compares both
with the saved exact canonical language, checks every interval choice,
and replays every constructed W2 path. The finite controls support the
implementation; Sections 2-5 establish the all-base statement.

```sh
python3 scripts/certify_odd_interval_pulses.py
python3 scripts/validate_odd_interval_pulses.py
python3 -m unittest tests.test_odd_interval_pulses -v
```

The frozen predecessor is results/entry_checkpoint_verification.json,
SHA-256 c4ef5fce7d7a50c4eea17a3922cbeb9cc162b4e0a29446c228b8e4ade7b4f979.
All 3350 non-overview bindings are preserved. Every package file is new.
