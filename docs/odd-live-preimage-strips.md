# Exact integer strips and four landmarks for complete second preimages

## 1. Result and scope

Let b=2m+1 admit a stationary auxiliary Q root word S of length L.
The frozen classification gives m>=2. The preceding
[three-height theorem](odd-repeated-preimage-strips.md) describes the
necessary prefix language Pre(Pre(S)). This note strengthens its
description for every such base b>5:

* Every complete accepted path has no second-addition carry switch.
* The normalized pending value satisfies the integer equality
  rho_i=r_i+m*h_i, with h_i in {-1,0,1}, not merely a congruence.
* First-addition carry switches occur at at most four target phases
  per root block, with 4w in +/-{3,6} modulo 2b+7.
* An exact layered NFA has at most 160 states per phase, or 320 when
  the intermediate word must differ from S.

There is a sharp exception in base five: a second carry switch can occur
on the last edge, whose target need not emit another pair. Every second
carry switch in every qualifying odd base has no possible next edge.
Thus any prefix path in this second-preimage automaton contains at most
one such switch, at its end.

All languages here concern complete words of L radial pair sums with
unrestricted final carries. They are not assertions of finite-center
realizability. "Complete" does not mean that a finite center has closed.
The result controls second inverse composition only; arbitrary inverse
depth, temporal ranks, and ordinary Lychrel existence remain open.

## 2. From a residue to an exact lift counter

Use the notation of the frozen theorem. Reference r_i is in [0,2m],
r_0=r_L=1, and the intermediate output word has symbols

    y_i=s_i+m*epsilon_i,   epsilon_i=bit_i+d_i-1,
    h_0=0,                h_(i+1)=epsilon_i-h_i.

For inverse carry state (a,d_*,e,f,p), put rho=p+e-f. The exact raw
column equations give

    rho_(i+1)+rho_i=y_i+(b+1)*(E_i-f_i),
    r_(i+1)+r_i=s_i.

The three-height theorem proves h_i in {-1,0,1} for every reachable
path after the required internal critical-triple checks. Consequently

    q_i=(rho_i-r_i-m*h_i)/(b+1)

is an integer. Subtraction of the displayed equations yields the exact
recurrence

    q_0=0,     q_(i+1)=E_i-f_i-q_i.                 (1)

Before the first second-addition carry switch, q_i=0. At that first
switch the old proof's digit bounds give:

| Switch | New rho | New q | Forced new h | Forced new r | New pending p |
| --- | ---: | ---: | ---: | ---: | ---: |
| E=1, f=0 | b | 1 | -1 | m-1 | b-1 |
| E=0, f=1 | -1 | -1 | 1 | m+1 | 0 |

For example, in the first row rho=b and q=1 imply r+m*h=-1.
The ranges 0<=r<=2m and h in {-1,0,1} force h=-1,r=m-1.
The extremal normalized value rho=b forces (e,f,p)=(1,0,b-1).
The other row follows symmetrically. These deductions do not assume
that the current word has a realizable finite center.

## 3. Each first switch has no successor

Suppose first that the new r is m-1. Its reference class is A or C,
and its reference high first carry is d=0. The reference formula
s=b*(1+d)-k-1-d' gives s<=m+1. Whatever the next target bit,

    y=s+m*(bit-1)<=m+1<2m=b-1.

But the pending digit is p=b-1, so the required next low digit y-p
is negative. No next inverse edge exists.

If the new r is m+1, its reference class is B or D, with d=1 and
s>=3m-1. The pending digit is zero, while

    y=s+m*bit>=3m-1>2m=b-1.

The required next low digit y-p now exceeds b-1. Again no next edge
exists. Both strict inequalities hold for every m>=2.

More explicitly, enumerate reference low carry c, next high carry d',
and the proposed next bit. In the q=1 branch, k=m-1+c and

    low=(bit-2)*m+1-c-d'.

In the q=-1 branch, k=m+c and

    low-(b-1)=(1+bit)*m+1-c-d'.

The first expression is always negative and the second always positive.
The independent arithmetic check verifies all sixteen affine systems
over the unbounded integer domain m>=2. It checks the slope and the
value at m=2, rather than imposing an upper cutoff on the base.

By (1), every path agrees with the exact lift until its first switch,
and that switch has no successor. This proves that there can be no
later switch, no shifted-lift excursion that returns, and no internal
second carry switch on a complete accepted word.

## 4. The final boundary and the base-five exception

At the last target phase r_L=1. The two cases in the table require
1=m-1 or 1=m+1. For m>=2 only the first is possible, at m=2, b=5.
Therefore every complete accepted word in b>5 has E=f throughout,
q_i=0 throughout, and the exact integer strip rho_i=r_i+m*h_i.

The base-five exception is real. The certificate retains an accepted
path from the frozen exact graph with a second switch on its last edge.
Removing all such edges gives a proper sublanguage, verified by exact
finite-language inclusion and counts. This final pending state would
have no next pair edge, but necessary prefix acceptance permits every
final carry state. Deleting it without the b>5 hypothesis would change
the claimed language. No finite-center claim is made for that witness.

## 5. Four first-switch landmarks

If the first carries switch, digit bounds force u+v=b-1. Since E=f
on a complete b>5 path,

    rho'=(u+v)+E-b*f=(b-1)*(1-f) in {0,b-1}.

Combining this with the exact strip gives the necessary reference set

    r in {0,m,2m}.                                  (2)

Reference ranges allow only A(k=0) and D(k=2m) at the endpoints.
The value r=m occurs only at the critical states A(k=m) and D(k=m).
The frozen coordinate identities at r=m+j are

    A: 4w=4j-3,  B: 4w=4j+1,
    C: 4w=4j-1,  D: 4w=4j+3        (mod 2b+7).

The endpoint codes are +6 and -6. Substituting (2), with each class's
legal range, gives exactly the filter +/-{3,6}. Thus at most four
target phases can switch. More precisely, they are the critical reference
phases and their immediate successors; with q critical phases there are
exactly 2q candidate sites, and q<=2. These
are necessary sites; visiting one does not force a switch or a larger
entry delay. In particular, the previously recorded bases 75 and 147
still refute prediction of rank above two from a first switch alone.

An intermediate derivation kept the older modular candidates m-2 and
m+2, giving the weaker eight-site filter +/-{3,6,9,11}. Independent review
pointed out that those extra values require a nonzero modulus lift.
The exact equality proved here excludes that lift. Solving the two
integer equalities directly gives (2) and the four-site bound.

## 6. A smaller exact NFA

Construct the frozen height/history/carry NFA while discarding every
second carry switch. The preceding proof establishes language equality
for b>5, including the optional flag excluding intermediate S. Retain
all final carry states; do not introduce an unproved center condition.

For a fixed exact normalized value t, the number of carry states is
4 at t=-1 or b, 12 at t=0 or b-1, and 16 at 1<=t<=b-2. Summing
over the three possible values t=r+m*h gives:

| Reference r | Maximum total (height, carry) candidates |
| --- | ---: |
| r<=m-2 or r>=m+2 | 32 |
| r=m-1 or r=m+1 | 36 |
| r=m | 40 |

For example, the middle row of reference values r=m uses t=0,m,2m
and contributes 12+16+12=40. Multiplying by four two-bit histories gives
160 states per phase and 160(L+1) altogether. An avoidance flag doubles
these bounds. Short histories at the beginning do not increase them.
The bounds concern the NFA; determinization can be larger.

## 7. Controls and reproduction

The producer compares the complete constrained and unconstrained
languages for all 322 qualifying odd bases through 1001 and both choices
of the intermediate avoidance flag: 644 complete graphs. Among them,
53 bases have reachable second switches, totaling 632 switch edges over
the two flags. Only fourteen edges reach accepting final states, all in
base five. Without the avoidance flag, its full language has 368 words
and its aligned sublanguage has 240. With the flag those counts are
268 and 140. Both differences are 128 distinct words, so removing the
exception changes the language substantially, even though it is confined
to one final spatial phase.

The independent checker rebuilds the original graph from raw
addition columns, filters it, and counts distinct words independently.
It also verifies every original second-switch edge has no successor,
and that every complete exception is final and in base five. These
finite controls are separate from the unbounded proofs above.

```sh
python3 scripts/certify_odd_live_preimage_strips.py
python3 scripts/validate_odd_live_preimage_strips.py
python3 -m unittest tests.test_odd_live_preimage_strips
```

All files in this package are new. The frozen predecessor is
`results/recurrence_checkpoint_verification.json`, SHA-256
`03a54a053f2753ef27956b10c388971f9250686c4578aab99c2a013be6db6c36`.
All 1,351 non-overview bindings are preserved. No novelty claim is made.
