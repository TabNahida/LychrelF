# A stationary buffer in every base congruent to four modulo six

**English** · [简体中文](stationary-base-family.zh-CN.md) · [Topic index](topics.md)

The result concerns the compressed plateau P_b, with retained
width and leading zeros, as defined in [stationary plateau buffers](stationary-plateau-buffers.md).
It does not construct one finite seed with infinite survival or an ordinary
Lychrel number.

## 1. Algebra behind the five-coordinate relation

Write a stationary transition as

    (c,d,e,f,k) --s/s--> (c',d',e',f',k').

The column equalities are

    u = s+c-b*c',
    v = s+d'-b*d,
    t = u+v,
    a = t+e-b*e',
    k' = t+f'-b*f,
    a+k=s.

We construct a closed subrelation with e=1-c and e'=1-c'. We do not need
to claim that this equality holds on every reachable state in every base.
Under these equalities, stationarity is equivalent to

    s = b*(1+d)-k-1-d'.

Let h=d-f and x=k+b*c+h. Eliminating the column digits gives

    x' = -2*x+2*b-2+(2*b+1)*c+(b+2)*h.             (1)

When b=1 mod3, both state-dependent coefficients vanish modulo3, so
x'=x mod3. The required terminal-carry-one root has x=b=1 mod3.
This congruence suggests the construction below. An invariant congruence
alone would not prove that a legal transition exists.

## 2. An explicit invariant permutation

Let b=6n+4, n>=0, and m=b/2=3n+2. Every x below is congruent to one
modulo three. The following states comprise a finite set Q_b:

| Class | Range of x | State (c,d,e,f,k) | Next x |
| --- | --- | --- | --- |
| A | 1<=x<m-1 | (0,0,1,1,x+1) | b-4-2x |
| E | x=m-1 | (0,0,1,0,m-1) | b, to class B |
| B | m<x<=b | (0,1,1,0,x-1) | 3b-2x |
| C | b<=x<=b+m-2 | (1,0,0,1,x-b+1) | 3b-3-2x |
| D | b+m<x<=2b-1 | (1,1,0,0,x-b-1) | 5b+1-2x |

At x=b both B and C occur. The B_b successor is C_b. Every other target
is the unique displayed state with the stated next x. In particular E's
successor is B_b. The n=0 class A is empty; all formulas remain valid.

The congruence excludes the gaps between the intervals. The class sizes
are n,1,n+1,n+1,n+1, hence |Q_b|=4n+4=(2b+4)/3.

The affine successor is a permutation. Its images can be listed exactly:

* A maps to x=4,10,...,b-6 (empty when n=0).
* C maps to x=1,7,...,b-3.
* B except B_b maps to x=b+6,b+12,...,2b-4 (empty when n=0).
* D maps to x=b+3,b+9,...,2b-1.
* E maps to B_b and B_b maps to C_b.

The first two lists partition all permitted x below b; the next two
partition all permitted x above b. Each list is injective. Together with
the two distinct states at b, they cover Q_b exactly. Thus every state
is on a finite cycle. In particular C_b=(1,0,0,1,1), the required root,
has a return of length at most (2b+4)/3.

## 3. Every proposed edge satisfies the exact carry equations

For a displayed successor q'=(c',d',e',f',k'), define

    s=b*(1+d)-k-1-d'.

The interval table implies c'=d. Thus

    v=b-k-1,
    u=b-k-1-d'+c,
    a=s-k.

Every state has legal carry bits and 0<=k<b. The values of k that could
make u fail are avoided by the table: no state has c=0,k=0; C has k>=1;
D has k<=b-2; and B_b, the only c=0,k=b-1 state, has d'=0. Thus u and v
are digits.

Writing y=x' for the target scalar, the low F digit is

| Class | a |
| --- | --- |
| A | y+1-d' |
| E | 0 |
| B | y-b+1-d' |
| C | y-d' |
| D | y-b-d' |

The target ranges show 0<=a<b in every case. For A, 4<=y<=b-6; for B,
b<=y<=2b-4; for C, 1<=y<=b-3; for D, b+3<=y<=2b-1. These ranges are
allowed to be empty. At B_b the formula gives a=1. Therefore s=a+k lies
in [0,2b-2]. The identity for s gives t+e=a+b*e', and equation (1) gives
t+f'-b*f=k'. Since a and k' are legal digits, both F columns are legal.
This proves each edge directly, without assuming realizability at a
finite center.

The input symbols avoid b-1. In A,E,C they are at most b-2; in B,D they
are at least b. This also follows from the legal Z columns and c'=d,
with the boundary cases checked above.

The root's first symbol is 2 in base four and b-3 in every larger member
of this family. Therefore it is at most b-2. A literal finite word with
at least one matching outer pair always has a defined next P_b map,
regardless of its finite center.

## 4. Why finite centers lose at most one certified pair

Follow the root cycle, and let S be its periodic input word. A formal
stationary ray alone would be insufficient here; we need a statement
about every actual finite input with this outer prefix.

First, none of the symbols s_i is b-1. Therefore the Z low carry after
column i and the Z high carry before column i are both determined by
whether s_i>=b. For K known pairs, the prescribed opposite Z digits and
the second-addition sums t_i are exact through i=K-2. At i=K-1 there
can be one unknown inward Z carry.

The only state on Q_b where t=b-1 is E. To see this, use

    t=a+b*(1-c')-(1-c).

For A, t=b-1 would require a=0, but a>=3. For B it would require a=b,
which is impossible. For C it would require a=-1. For D it would require
a=b-1, so y=2b-1 and d'=0; however the target at y=2b-1 is class D and
has d'=1. For E, a=0 and c=c'=0, so t=b-1 exactly.

E is followed by B_b. The latter has s=b, c=0 and prescribed d'=0,
so its second-addition sum t is zero. Even if B_b is the innermost known
pair, its uncertain inward Z carry only changes t from zero to one;
both values kill the F carry because b>=4.

Consequently every outward F carry through pair K-2 is forced: a
noncritical t forces it directly, and an E column receives carry zero
from its following B_b column. The low F carries and digits are already
determined from the low end. The pending high output at pair i is the
previous high F digit (with the terminal F carry at i=0); these forced
carries make it equal to the prescribed cycle value through i=K-2.
Thus the actual map's first K-1 output pair sums match S.

For K=1 no output pair is promised, but map existence still follows from
the root outer sum. Induction now gives, for every K>=1,

    K matching pairs -> at least K defined plateau maps.

This proves arbitrarily long finite plateau durations in every base
b=4 mod6, with arbitrary digit splits, arbitrary finite center, either
center parity, and even an empty center. Increasing the duration changes
the seed. It does not establish infinite survival of one finite word.

## 5. Exact cycle length from a multiplicative order

The permutation has a simpler arithmetic representation. Write

    r=(x-1)/3, M=4n+5.

Give states with $`x<b`$ the label $y=r$, give $B_b$ label $y=2n+1$, give $C_b$
label $y=2n+2$, and give every state with $`x>b`$ label $y=r+1$. These labels are
exactly $0,1,\ldots,M-2$. Direct substitution into the table shows that the
successor is the affine permutation

    F(y)=2n-1-2y modulo M

with the vertex y=M-1 removed and its two incident edges joined. More
explicitly, E has y=n and

    n -> M-1 -> 2n+1 -> 2n+2

under F. In Q_b this is E -> B_b -> C_b. Every other edge is unchanged.
Since M is odd, F is a permutation. The removed vertex therefore lies
on the root's F cycle, exactly two steps before the root; removing it
reduces the root period by one.

To remove the affine constant without assuming that three is invertible
modulo M, use the injective coordinate

    z=3y-(2n-1) modulo 3M.

The y residue classes map bijectively to one residue class modulo three,
and F acts as z -> -2z modulo 3M. The root y=2n+2 has z=M+2. Hence its
F period is the multiplicative order of -2 modulo

    D = 3M / gcd(M+2,3M)
      = (2b+7) / gcd((2b+13)/3,2b+7).

The gcd is either one or three: it divides six, and M+2 is odd. It is
three exactly when n=2 mod3, equivalently b=16 mod18. Thus the explicit
stationary pattern has the exact period

    length(S) = ord_D(-2)-1,
    D = (2b+7)/3 if b=16 mod18,
        2b+7 otherwise (within b=4 mod6).

Examples b=4,10,16,22,28,34 have periods 3,8,11,7,5,19 respectively.
This formula explains variable pattern lengths without claiming that
these are shortest root returns in the entire unrestricted fixed graph.

## 6. Controls and unresolved classification

The certificate includes the affine state rows and all 21 possible source
and target cells. Every cell is an unbounded cone in the parameters n,j.
Ten cells are infeasible; eleven contain legal edges. Each legal cell
stores exact rational nonnegative combinations proving both digit bounds,
carry equalities, stationary output, and exclusion of critical sums.
An infeasible cell instead supplies a nonnegative combination equal to
-1. The independent validator reconstructs the constraints and equalities,
then checks these rational identities coefficient by coefficient. No
finite cutoff on n is used in this part of the verification.

The table covers every integer source: successor x is one modulo three,
and the gaps between consecutive target intervals contain only the other
two residues. The double x=b is resolved by E->B_b and B_b->C_b. The
independent validator also checks the affine shortcut identities
symbolically. The interval partition and finite-center induction above
remain explicit mathematical parts of the proof.

Finite certificates include bases 4,10,...,124, with their full
permutations, constructed root patterns, and complete unrestricted-output
phase graphs. The independent validator solves the column equations
without importing the new producer module, checks phase-graph
completeness, and replays literal finite centers and full guaranteed
durations. These controls support the proof, rather than bounding its
base parameter.

An earlier read-only exploratory run additionally checked all constructed
permutation transitions and cycle-order formulas in 1001 bases through
6004 (2,006,004 states), and complete phase graphs in 101 bases through
604 (35,264 states). These historical diagnostic counts are not inputs
to the current certificate or a premise of the all-base theorem.

The construction is sufficient, not a complete classification of bases.
Bases 12 and 18 already show that 4 mod6 is not necessary. Read-only
complete graph enumeration through base120 finds positive bases:

    4,10,12,16,18,22,28,34,40,42,46,52,56,58,60,64,70,72,
    74,76,82,88,90,94,100,104,106,108,112,118.

No all-odd-base exclusion is claimed. No statement about finite centers
is inferred merely from a reachable cycle; Section 4 supplies the needed
separate argument.

## 7. Reproduction and preserved evidence

All 1040 non-overview bindings of the preceding even-core checkpoint are
retained. The predecessor's README and experiment overview may change;
its implementation, proofs, and artifacts remain frozen.

```sh
python3 scripts/certify_stationary_base_family.py
python3 scripts/validate_stationary_base_family.py
python3 -m unittest tests.test_stationary_base_family -v
```

Artifacts: [certificate](../results/stationary_base_family_certificate.json.gz),
[independent validation](../results/stationary_base_family_validation.json),
[implementation](../lychrelf/stationary_base_family.py), and
[predecessor checkpoint](../results/even_core_checkpoint_verification.json).
