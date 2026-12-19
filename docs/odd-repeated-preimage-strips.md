# A three-height invariant for repeated odd-base predecessors

## 1. Result and scope

Let b=2m+1 be any odd base with a stationary auxiliary Q root word S,
and put L=len(S). The one-step predecessor language was previously
described by bits and at most two disjoint local triple constraints.
This note proves a uniform invariant for its next inverse composition:
the alternating bit height has only the three values -1, 0, and 1.
Consequently the complete necessary prefix language Pre(Pre(S)) has an
exact layered nondeterministic finite automaton with at most 192 states
per phase and at most 192(L+1) states altogether. If the intermediate
word is required to differ from S, the corresponding bounds are 384
and 384(L+1). These bounds do not depend on the base.

There is also a spatial reduction: a first- or second-addition carry
switch can occur only at at most twelve modular-coordinate landmarks
in one complete root block. Away from those landmarks the first carries
propagate deterministically, and the next low second carry equals the
current high second carry.

The automata recognize necessary prefix paths and permit every final
carry state. They do not require a compatible finite center. The size
bound applies to the NFA, not its determinization. Neither the invariant
nor the landmark reduction bounds the number of inverse compositions,
proves a universal entry-delay bound, or excludes all critical odd-base
growth cycles. No conclusion about arbitrary infinite Q orbits or
ordinary Lychrel numbers follows here.

## 2. A residue strip for an arbitrary prescribed output word

Use inverse carry state (a,d,e,f,p), next state (A,D,E,F,P), input pair
sum x, output pair sum y, and first-addition digits u,v. The raw equations
are

    u=x+a-bA,                 v=x+D-bd,
    low=u+v+e-bE,             P=u+v+F-bf,
    y=low+p.

Define rho=p+e-f and rho'=P+E-F. Elimination gives

    rho'+rho=y+(b+1)(E-f),                              (1)
    2x=rho'-a-D+b(A+d+f)-E.                            (2)

Every normalized pending value is in [-1,b]. For a fixed output word
y_0,...,y_(L-1), its residue at every phase is therefore determined by

    alpha_0=1,
    alpha_(i+1)=y_i-alpha_i mod (b+1).                 (3)

Each residue other than b has one lift in [-1,b]. Residue b has the two
lifts -1 and b. This does not give twice as many carry states: at rho=-1
only (e,f,p)=(0,1,0) is legal, and at rho=b only (1,0,b-1) is legal.
At residues 0 and b-1 there are three legal (e,f) choices; at an interior
residue there are four. Including (a,d), the candidate-state counts are

| Residue | Candidate states |
| --- | ---: |
| 1 through b-2 | 16 |
| 0 or b-1 | 12 |
| b | 8 |

Thus a fixed output word has at most sixteen reachable inverse carry
states at each phase, independently of the base and word length.

## 3. Rigidity away from three defect residues

A second-addition carry switch E!=f forces u+v=b-1. Indeed E=1,f=0
requires u+v>=b-e and u+v<=b-1-F, hence e=1,F=0 and equality; the
opposite case has e=0,F=1. The two resulting rho' values are b and -1.
Consequently a second carry switch is possible only at residue b.

A first-addition carry switch A!=d is equally constrained. Since

    u-v=a-D-b(A-d),

digit bounds force either (a,d,A,D)=(1,0,1,0) or (0,1,0,1). In both
cases x=b-1 and u+v=b-1. The possible rho' values are then
-1,0,b-1,b. Hence a first carry switch is possible only at residues
0,b-1,b.

At an interior target residue 1<=rho'<=b-2, both switches are forbidden:

    A=d,    E=f,
    D=(rho'-a) mod 2,
    x=(rho'-a-D+2bd+(b-1)f)/2.                        (4)

Only the bit F remains to be chosen. This is an exact local reduction;
the digit bounds still decide which of those choices are legal.

The residue condition alone does not imply that a path exists. Equation
(1) also requires y=rho+rho' on an interior edge. For example, in base
five the one-symbol output word [8] has residues 1,1 but has no inverse
root path: 8 differs from 1+1 by b+1. An early full-product inference
that omitted this lift check was rejected. The implementation retains
the exact lift equation and all digit inequalities.

## 4. The alternating bit height

For the reference stationary state (c_i,d_i,1-c_i,1-d_i,k_i), put
r_i=k_i+d_i-c_i. The reference equations give

    r_(i+1)+r_i=s_i,             r_0=r_L=1.

The existing exact one-step theorem writes every predecessor word as

    y_i=s_i+m*(f_i+d_i-1),                             (5)

where the target bits satisfy:

* At critical A(k=m), f_i=1 requires both neighbors to equal one.
* At critical D(k=m), f_i=0 requires both neighbors to equal zero.

Define an integer height, without reducing it modulo anything:

    h_0=0,
    h_(i+1)=f_i+d_i-1-h_i.                            (6)

Combining (1), (5), and the reference recurrence proves

    rho_i = r_i+m*h_i mod (b+1).                      (7)

An unconstrained binary word would allow an interval of i+1 height
values at phase i. The next argument shows why actual inverse paths
reading the one-step language never need that growing interval.

## 5. Proof that the height stays in {-1,0,1}

Assume by induction that the current height is -1, 0, or 1. An escape
to -2 can only use h_i=1, d_i=0, f_i=0. Here c_i is either zero
(class A) or one (class C), and the reference ranges are

    A: 0<=k<=m,       C: 2<=k<=m.

The residue r+m has its unique legal lift r+m. Write the inverse
second-carry bits as e,f, distinct from the target bit f_i. Then

    p=r+m-e+f,
    y=s-m,
    low=y-p=-2k+c_i-d_(i+1)+e-f.                     (8)

For C this is at most 2-2k<0. For A it is negative whenever k>=1.
The only remaining possibility is A(k=0). That reference state has the
unique predecessor critical A(k=m). If its target bit was g, then (6)
and the induction hypothesis give 1=g-1-h_(i-1), which forces
g=1 and h_(i-1)=-1. The critical-A rule therefore forces the current
target bit to be one, contradicting the escape choice f_i=0.

An escape to +2 can only use h_i=-1, d_i=1, f_i=1. Now

    B: m<=k<=2m-2,    D: m<=k<=2m,
    p=r-m-e+f,
    y=s+m,
    low=6m+c_i-2k-d_(i+1)+e-f.                       (9)

In B, this is at least 2m+2, above the maximum digit 2m. In D it
exceeds 2m whenever k<=2m-1. The only remaining possibility is
D(k=2m), whose unique predecessor is critical D(k=m). Equation (6)
then forces the previous target bit to be zero and the previous height
to be one. The critical-D rule forces the current target bit to be
zero, contradicting f_i=1.

The initial height is zero, so induction excludes both exits. The
argument uses only the reference ranges, raw low-digit bounds, and
the exact critical neighbor rules. It does not assume any first-carry
alignment, any temporal period, or a numerical upper bound on b.

As a separate exact arithmetic check, all 64 parity/class/carry systems
for the two escapes are infeasible outside the two stated endpoint
exceptions. The independent checker eliminates integer parameters
without imposing a finite box. The written neighbor argument handles
those exceptions; checking the local inequalities alone would leave
that essential step missing.

## 6. At most twelve carry-switch landmarks

At target phase i, (7) and h_i in {-1,0,1} show that a defect residue
can occur only at the following reference r values:

| Height | Reference r values giving residues 0,b-1,b |
| --- | --- |
| 0 | 0,2m |
| 1 | m+2,m,m+1 respectively |
| -1 | m,m-2,m-1 respectively |

Thus a switch requires

    r in {0,2m,m-2,m-1,m,m+1,m+2}.                   (10)

The endpoint values occur only in A(k=0) and D(k=2m). Each other
value occurs in at most two ordinary reference states, giving at most
twelve candidate target phases in one root-return period. Overlaps
in small bases only reduce the bound.

There is a particularly short arithmetic encoding. Let N=2b+7 and w
be the frozen modular coordinate on the stationary root cycle. For
r=m+j the coordinate satisfies

    A: 4w=4j-3,    B: 4w=4j+1,
    C: 4w=4j-1,    D: 4w=4j+3        (mod N).

The endpoints give 4w=6 and -6. All possible switch sites therefore
belong to

    4w in {+/-3,+/-5,+/-6,+/-7,+/-9,+/-11} mod N.    (11)

The root cycle visits each coordinate once. Formula (11) is a
necessary landmark filter; visiting a landmark does not guarantee a
switch, an accepted prefix path, or any particular temporal delay.
Second-carry switches have the sharper filter {+/-5,+/-7}.

## 7. Exact linear-size second-predecessor automata

The NFA state at phase i consists of the height h_i, the previous two
target bits, and one inverse carry state. The stationary reference
phase is fixed by i. For either next target bit, first check the
critical triple that has just become complete, then compute its output
symbol from (5), update the height by (6), and use the exact inverse
edge relation of Section 2. Every final carry state is accepting.
The frozen one-step theorem, Section 5 of
[odd-stationary-preimages.md](odd-stationary-preimages.md), proves that
all critical triples are internal to the word. Thus the delayed check
at i-1 has verified every triple before the final layer is accepted.

There are at most three heights, four two-bit histories, and sixteen
carry states for the residue prescribed by (7). Therefore each phase
contains at most 3*4*16=192 states. Initial phases use shorter histories
and satisfy the same bound. Each state tries two target bits and at most
sixteen local inverse edges per bit. This also gives a base-independent
linear bound on the transition count. For bit complexity, arithmetic
on base-sized integers and the supplied stationary word still costs
time; the claim is not constant time in the bit length of b.

To recognize Pre(Pre(S) minus {S}), append a bit recording whether any
target bit differed from 1-d_i, and require that bit at acceptance.
This doubles the bound. The NFA excludes S at the intermediate row
only. It makes no additional assumption about its outer input word,
and does not silently replace the stated language with a different
avoidance-layer convention.

## 8. Controls, counterexamples, and unresolved inferences

The certificate reconstructs both complete automata in all 322 positive
odd bases through 1001, and compares their determinized languages with
two compositions of the older exact inverse-language engine. This
includes 38 critical bases. The independent validator rebuilds the
graphs from the raw two-column equations, compares every state and
edge through canonical graph digests, and recomputes distinct accepted
word counts. No word sampling is used for those language comparisons.

All first- and second-carry switch witnesses are constrained to accepted
paths. Among the critical controls, accepted first switches occur in
bases 5,51,75,147,315,447,491,515,531,651,735,767,887,923. Accepted
second switches occur only in base five within this control range.
These are bounded observations. In particular, the first-switch
criterion is not sufficient to predict an entry delay above two:
bases 75 and 147 have such switches, but their independently frozen
avoidance ranks are two. Bases five,51,767 have ranks 14,6,3.

The observed height bound was initially only a numerical pattern. The
proof in Section 5 establishes it without the control cutoff. By
contrast, neither the observation about second switches nor any
universal temporal-rank conjecture has been promoted to a theorem.

Further composition must account for the actual input words emitted
by this NFA. They are not assumed to retain the simple bit form (5).
The next useful question is whether their residue coordinates admit
a new finite set of heights or a contracting transfer across the
twelve landmarks. The present proof does not answer that question.

## 9. Reproduction and preservation

```sh
python3 scripts/certify_odd_repeated_preimage_strips.py
python3 scripts/validate_odd_repeated_preimage_strips.py
python3 -m unittest tests.test_odd_repeated_preimage_strips
```

The frozen predecessor is `results/structure_checkpoint_verification.json`,
SHA-256 `d00bbeb7ad1c6141a5f30bfbfe732e7a8e75446b03598ed45eff84874b951203`.
All 1,315 non-overview bindings are preserved. This package adds new
proof, implementation, producer, validator, tests, certificate, and
validation report files. It does not modify any frozen artifact.
No novelty claim is made.
