# An exact fourth-entry center filter and a restricted width-three image

## 1. Result and the unresolved prefix condition

For the single-critical valuation-three setting with

    Pre^2(P2)=empty, Pre^3(P3)=empty, Pre^4(P1)=empty,

the [boundary review](odd-valuation-three-four-row-cutoff-review.md)
shows that a source of retained width M=2L-1 can first acquire the
stationary prefix S only at time four, through penultimate prefix P1.
These premises hold in every single-critical stationary-positive base
b=2m+1 with v2(b+5)=3 and m>=786433, and separately in the frozen
base-3507 example.

This note replaces the remaining four actual center closures by an
exact terminal acceptance condition on a three-row P1 prefix path.
It also proves that every actual fourth entry from width M leaves,
after stripping its first S block, a retained width-three center in
the much smaller family

    q_T=2T(b+1)+1,    T odd, 1<=T<=2m-1.                 (1)

There are m centers in this necessary family, rather than b^3 arbitrary
width-three words. All m choices are locally compatible with the last
two center equations. This local fact does not prove that all, or any,
are reached by a complete-root three-row path. The new terminal gate
is an exact language reduction, not an emptiness theorem for that
language. No new minimum initial width, all-width growth coefficient,
arbitrary auxiliary termination, or ordinary Lychrel construction is
claimed.

The [companion verifier](../scripts/verify_odd_valuation_three_fourth_entry_center_filter.py)
checks the unbounded affine center cases, compares the reduced formula
with literal digit addition in finite controls, and checks only the
last three raw columns of the frozen short base-3507 witness. It writes
[this report](../results/odd_valuation_three_fourth_entry_center_filter.json).
No historical complete inverse product is replayed.

## 2. Widths and terminal states

Write the hypothetical actual chain as

    X0 -> X1 -> X2 -> X3 -> X4,
    width(Xj)=2L-1+j,
    prefix(X3)=P1, prefix(X4)=S.

Central reflection of X0 gives a synthetic necessary L-pair word X0*.
The three-row necessary chain is

    X0* -> prefix(X1) -> prefix(X2) -> P1.

Order rows from P1 outward: row one maps prefix(X2) into P1; row two
maps prefix(X1) into prefix(X2); row three maps X0* into prefix(X1).
A raw row state is (a,d,e,f,p), with rho=p+e-f.

Every complete path into P1 has terminal normalized value rho=1.
The exact interval parity identity gives a+d=1 because m is odd and
the selected interval has length one. Thus row one's terminal state is

    R1=(a,1-a,e,f,1-e+f).                                (2)

X1 has width 2L and an empty center. Therefore row two must end at

    R2=(g,g,h,h,z),    g,h in {0,1}, 0<=z<=2m.          (3)

The actual image X2 then has the single middle digit z. In particular
z is the second row's terminal pending digit, not an independently
chosen center parameter.

The terminal state of the path P1->S is

    R0=(0,0,1,F,F),    F in {0,1}.                      (4)

To justify the fixed low bit in (4), the one-step predecessor encoding
is determined by the input word P1. Its last symbol is the stationary
last symbol m, since no critical interval reaches the final C(k=m)
source. The last reference high first carry is zero, so its last
encoding bit is one. This is the terminal low second carry. The
final high bit F remains free because the terminal normalized value
is the interior value one. These facts follow from the frozen
[one-step language](odd-stationary-preimages.md) and
[interval-center proof](odd-interval-centers.md).

## 3. Eliminating the last two center closures exactly

From (2), the middle first digit in X2->X3 is

    u=2z+a-b*(1-a).                                    (5)

It is odd because b is odd and the first carries are unequal. If this
center closes, the two-digit center of X3, written least-significant
digit first, is

    [v,p]=[2u+e-bf, 1-e+f].                            (6)

Their sum is

    T=v+p=2u+1-2mf.                                    (7)

By (4), the first addition in X3->X4 starts and ends with carry zero.
Both first digits equal T, so it is defined exactly when 0<=T<=2m.
Its second addition has incoming carry one, giving residual integer
2T(b+1)+1. Its outgoing bit is F, precisely the appended pending
digit in (4). Thus no extra last-map condition remains once T is a
legal digit.

**Exact center filter.** For the fixed bits a,e,f and a digit z, both
centers close if and only if

    u is odd and 1<=u<=2m-1,
    f=0 when u<m; f=1 when u>=m,
    e=1 when u=m.                                     (8)

When u!=m, e is unrestricted. To prove necessity, first u must be a
digit. It is odd, so its range is 1 through 2m-1. If f=0, then
T=2u+1<=2m forces u<m. If f=1, T=2u+1-2m>=0 forces u>=m.
At u=m and f=1, the digit v in (6) equals e-1 and is legal only
for e=1. This proves all restrictions in (8).

Conversely, for u<m and f=0, the odd digit u is at most m-2.
Hence v=2u+e is legal, as are p=1-e and T=2u+1. For u>=m and
f=1, v=2u+e-(2m+1) is nonnegative, except for the excluded pair
u=m,e=0, and its maximum is 2m-3+e. The digits p=2-e and
T=2u+1-2m are also legal. Thus (6) and both additions close.

The lower center z lies in 0..m-1 for a=1, or m+1..2m for a=0.
The omitted digit z=m cannot satisfy (5). For the same u, the two
possible z values differ by m+1:

    z=(u-1)/2 if a=1,
    z=(u+b)/2 if a=0.                                  (9)

In an actual fixed root word the allowed first-carry branch may already
be determined by the spatial history. Equation (9) does not assert that
both branches are globally reachable.

## 4. The residual family and local completeness

Equation (7) and (8) imply that T is odd in 1..2m-1. Conversely every
such T supplies exactly one u and f:

    T=3 modulo4: f=0, u=(T-1)/2;
    T=1 modulo4: f=1, u=m+(T-1)/2.                     (10)

Since m is odd, both values of u are odd and lie in their required
ranges. Only T=1 requires e=1; otherwise either e is allowed. For
each choice of a, (9) then gives a legal z. There are exactly 4m-2
accepted choices of (a,e,f,z): two for T=1 and four for each other T.
The two empty-center bits g,h of (3) are still independently permitted
by the terminal gate, giving 16m-8 terminal tuples before root-reachability
constraints. These are counts of local closures, not full paths.

The retained base-b digits of (1) are

    [2T+1,2T,0]              if T<m,
    [2(T-m),2(T-m),1]        if T>=m.                   (11)

For m=1 modulo eight, the first branch's digits are respectively
3 and 2 modulo four, with a retained leading zero. In the second
branch the first two equal digits are multiples of four. Leading zeros
are retained throughout this auxiliary problem; the first branch still
has retained width three.

Every center in (1) has an explicit defined width-two predecessor:

    Q_b(T,2)=(q_T,3), with source digits [T,0].          (12)

Indeed its first sum has digits [T,T] and no overflow, and its second
sum plus one is exactly (1). For T=1 modulo four there is even a
width-one predecessor of that width-two source:

    Q_b((T-1)/4,1)=(T,2).

The digit (T-1)/4 is at most (m-1)/2, so the first addition is defined
and the second gives 4*((T-1)/4)+1=T<b. These are explicit short
trajectories into every residual center, or into the indicated subfamily;
they do not prove that those trajectories subsequently acquire S.

The restricted family is a necessary target for any later repeated
S acquisition from a short entry. It does not itself exclude such
acquisition. Nor may it be narrowed by simply demanding canonical
three-digit length: that would incorrectly remove the first branch.

For an unbounded algebraic check put m=8t+1, t>=1, and u=2v+1.
The cases of (8) become

    f=0: 0<=v<=4t-1;
    f=1,e=1: 4t<=v<=8t;
    f=1,e=0: 4t+1<=v<=8t.

Split each range at T=m to choose the final carry F. The two split
points are v=2t for f=0 and v=6t for f=1. For both a choices and
both e choices this gives sixteen affine domains. The verifier checks
every digit bound and equation on each entire domain. Since each
inequality is affine in v, its minimum is at a v endpoint; substituting
that endpoint gives an affine expression in t, checked on t>=1 by
its slope and its value at one. Finite controls are supplementary,
not substitutes for this unbounded argument.

## 5. An exact three-row boundary language

The remaining outer closure is also a local condition. Let row three's
last source state be B=(a3,d3,e3,f3,p3), its last emitted input be x3,
and its last target state be R3. Require

    x3 is even,
    R3=(d3,a3,f3,e3,p3_next).                           (13)

The source middle digit is then z0=x3/2. Legal raw input bounds make
z0 a digit. The reflected first digits both equal

    u0=2z0+a3-b*d3,

and the reflected second digits both equal

    v0=2u0+e3-b*f3=p3_next.

Thus the final raw column in (13) is exactly the actual middle column
of X0->X1. This is the frozen central reflection identity, now used
as a necessary and sufficient last-edge condition.

The full acceptance rule for a complete three-row P1 path is:

1. Its outer last edge satisfies (13).
2. Its second terminal row satisfies the empty-center form (3).
3. Its first terminal row satisfies (2), and its second-row pending
   digit z satisfies the exact filter (8).

To recover an actual source, keep the outermost emitted radial symbols
at phases 0 through L-2 and replace its last symbol x3 by the middle
digit x3/2. This is a word of L-1 radial pairs and one digit, hence
retained width 2L-1. Split each pair sum into any two legal digits.

**Language equivalence.** The resulting radial language is exactly
the language E_(2L-1) of sources that ever acquire S under the stated
prefix-exclusion premises.

Necessity follows from the sole possible horizon four, reflection of
the first actual middle column, the empty center of X1, and the last
two closures just proved. For sufficiency, a complete raw prefix path
starts at actual exterior Q roots. Its reflected last edge closes
X0->X1 with no remaining center. The equal carry pairs in (3) close
X1->X2 and produce the digit z. The filter closes X2->X3 and
X3->X4. The one-step P1->S path exists by the interval theorem, and
its final high bit can be chosen as the actual center's final carry.
Radial sums determine both additions independently of their legal digit
splits, so the preceding output words and the following source words
are compatible as actual digit words. Every map is defined.

The source cannot enter earlier by the frozen horizon exclusions.
Consequently this construction gives exact fourth entry. The language
is equivalently Pre_actual^4(T_(2L+3)), but the gate removes all free
target-center enumeration and the final prefix row into S. It leaves
the root-reachable three-row P1 language as the remaining substantive
problem. It is not legitimate to replace that language by all local
terminal states counted in Section 4.

## 6. Frozen witness control and failed shortcuts

The saved minimum-width base-3507 witness has L=696 and starts at
width 1391. Its last three necessary raw columns, ordered inner to
outer, are reconstructed locally from its saved digits and frozen
validated terminal carries:

| Row | Source state | Target state | Input | Output |
| ---: | :--- | :--- | ---: | ---: |
| 1 | (1,1,1,0,1751) | (1,0,0,0,1) | 3507 | 1753 |
| 2 | (1,0,0,1,2637) | (0,0,1,1,871) | 2188 | 3507 |
| 3 | (1,0,0,0,1362) | (0,1,0,0,826) | 412 | 2188 |

The outer edge is reflected and has even input 412, giving source
middle digit 206. The second row closes empty and gives z=871.
The first row has a=1,e=f=0, so

    u=1743, T=3487, P1 center=[3486,1].

Equation (11) gives residual digits [3468,3468,1], exactly the saved
center of the final S occurrence. Full-prefix reachability and all
earlier literal maps remain frozen dependencies; only these three
affected raw columns and the small center arithmetic are checked here.

Literal center controls exhaust all choices of a,e,f,z for m=9,17,25,
and 1753, comparing literal digit-by-digit addition with (8)-(11).
They agree with the exact accepted count 4m-2 and all m residual
values in every case. Corrupting empty-center carries, the reflected
outer target, or the exceptional e=1 requirement at u=m is rejected.

An initially tempting parity-only exclusion fails: a one-digit center
legally supports unequal first carries, and the base-3507 path realizes
it. The stronger center equations also fail to eliminate the entire
local family, because (10) realizes every odd T locally. Any further
exclusion must use the full prefix history, the outer reflection, or
the subsequent dynamics of the restricted residual centers. The mere
fact that the residual width is three is not a termination proof.

## 7. Preservation and reproducibility

```sh
python3 -B scripts/verify_odd_valuation_three_fourth_entry_center_filter.py
```

The baseline is `results/valuation_three_uniform_checkpoint_verification.json`,
SHA256 `29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee`.
The verifier checks all 2300 direct bindings across 2292 distinct
non-overview paths before and after its calculations. The report binds
this note, the new script, the frozen literal certificate and independent
report, and the mathematical prerequisites. No inherited file, historical
producer, complete product, or old test suite is changed or rerun.
The unbounded proof uses exact affine inequalities and written language
arguments; no proof-assistant formalization is claimed.
