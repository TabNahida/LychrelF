# Stationary growth obstructions beyond base nineteen

## 1. Results and scope

Write Q for the retained-width map

    s=c+R_n(c),
    Q(c,n)=(s+R_n(s)+1,n+1), provided s<b^n.

The [odd-base stationary-ray theorem](auxiliary-stationary-rays.md)
constructs a root-return radial word S whenever five is absent from the
signed powers of two modulo 2b+7. If S has L opposite pairs, the present
work proves, in each of 49 explicitly certified bases, that

    Q^t(C) begins S^k and t>=2  =>  initial_width(C)>=2Lk.    (1)

Thus no cycle of exact returns Q^(2Lq)(C)=S^q C', q>=1, exists at any
finite center width. This includes cycles mixing different q. Their
maximum accumulated block count is floor(initial_width/(2L)). Every
q-block return factors into q one-block returns. The scope is all
finite widths, all times, and all positive q in each certified base.

The certified bases at most 201 are

    9,13,19,25,29,33,39,41,43,45,49,53,55,59,61,69,73,
    79,85,89,91,93,99,105,107,109,111,117,119,125,129,
    133,135,137,139,145,149,153,159,165,167,169,175,179,
    187,189,193,195,199.

This extends the frozen base-nineteen obstruction to 48 additional
bases, including nine, thirteen, and twenty-nine. It avoids enumerating
the exponentially large preimage word sets: complete layered carry
relations supply the finite premises of an all-width theorem.

The same proof does **not** apply to the remaining positive odd bases
at most 201:

    5,51,65,75,113,141,147,173,185.

In base five the backward-persistence premise is actually false for
literal finite words, not merely for unclosed necessary paths. Section 6
records an exact counterexample. These exceptions are not positive
infinite-orbit results. Neither universal odd-base Q termination nor an
ordinary Lychrel number is established.

## 2. A conditional theorem with finitely checkable hypotheses

Fix an odd base b>=3 and its stationary root word
S=(s_0,...,s_(L-1)). Let h=(b-1)/2 and put

    T_i={s_i,s_i-h},  if s_i<b-1,
    T_i={s_i,s_i+h},  if s_i>b-1,
    T=T_0 x ... x T_(L-1).

The frozen root construction has no s_i=b-1, and these options are
legal pair sums in the stated census. Equality between T and the
complete preimage set is not assumed. An overapproximation suffices.

Use the paired-column state q=(a,d,e,f,p), with the first addition's
outside carry pair (a,d), second addition's pair (e,f), and pending high
output digit p. For input sum x, inward bits A,D,E,F, and output sum y,

    u=x+a-bA,       v=x+D-bd,
    l=u+v+e-bE,     P=u+v+F-bf,
    y=l+p,         q'=(A,D,E,F,P).                       (2)

All four carries are bits and all four digits u,v,l,P lie in [0,b-1].
The Q roots are (0,0,1,0,0) and (0,0,1,1,1).

The following four finite premises imply (1):

1. Every length-L Q-root carry path emitting S has its input word in T.
2. Every such Q-root path ends in the four-state set

       F={(0,0,e,f,1-e+f): e,f in {0,1}}.              (3)

3. Every length-L Q-root path whose output word lies in T emits S.
4. A source of width 2L-1 has no Q output with its L pairs in T.

The fourth premise is an exact central closure, not an unclosed path
condition. After the first L-1 output pairs, enumerate the source's
single middle digit x and require

    d,z=divmod(2x+a,b),
    f,l=divmod(2z+e,b),
    l+p in T_(L-1).                                  (4)

No shorter source can have an output containing L pairs. These checks
therefore account for every retained source width. Necessary paths are
used only to exclude possibilities or constrain actual trajectories;
no arbitrary path is promoted to a realizable finite seed.

## 3. Why the terminal states give exact center transport

Suppose an actual Q step emits S. Its source begins with a member of T.
Let c be the residual source center of width n, and M=b^n. Premise 2
forces the first-addition center boundaries to be (0,0). Consequently

    v=c+R_n(c)<M,

so the ordinary inner Q map is defined. The remaining second-addition
boundaries are (e,f), and the pending highest center digit is p=1-e+f.
The exact residual output center, of width n+1, is therefore

    v+R_n(v)+e+(p-f)M
      = v+R_n(v)+e+(1-e)M.                            (5)

Putting z=Q(c,n)'s value, the only possibilities are

    z                    when e=1,
    z+(M-1)              when e=0.                    (6)

This replaces the exponentially many block-normalization tables by one
terminal-state calculation. It includes n=0, for which M=1 and both
branches coincide. The entire expression comes from the actual carry
path, so its width and carry closure are already justified.

The shifted branch has a universal merger property, valid in every
b>=3:

    if Q(z+M-1,n+1) is defined,
    then Q(z+M-1,n+1)=Q(z,n+1).                       (7)

For n=0 the values coincide. Otherwise 1<=z<=2M-1, so its highest
digit is zero or one. If z's lowest digit is nonzero, adding M-1
subtracts one from that low digit and adds one to the highest digit.
All radial data and the next Q domain are unchanged. If the low digit
is zero, the subtraction borrows: the shifted lowest digit is b-1
and its highest digit is at least one. Its outside pair sum is at
least b, making Q undefined. Thus a defined continuation forces the
first case and proves (7).

## 4. Temporal stripping and the growth bound

Suppose Q^t(C) begins S and t>=2. Premise 1 puts its predecessor in T.
That predecessor is itself a Q image, so premises 3 and 4 force it to
begin S. Repeating backwards shows that Q^u(C) begins S for every
1<=u<=t. The initial C has width at least 2L: a source of width 2L-1
cannot output S by premise 4, and a shorter source cannot fit S.

Remove the first L pairs from C, leaving c. By (5)-(6), the center
after the first step is Q(c) or its shifted variant. Every later outer
step still begins S. The frozen exact two-branch padding identity
therefore forces each relevant inner Q map to be defined: an inner
first-addition overflow would change S's last pair by one. Equation
(7) merges the shifted branch after the second map. Hence

    strip_S(Q^u(C)) = Q^u(c),       2<=u<=t.            (8)

The stripped center is an exact retained-width integer. Exterior
digit splits need not match a canonical split.

If Q^t(C) begins S^k, apply (8) recursively. Each application removes
2L digits from the initial source, proving initial_width(C)>=2Lk.
It also shows that all intermediate times 2 through t already have
those k blocks.

A path of growth returns lifts, by exact conditional padding, to a
literal trajectory from its initial center whose endpoint begins
S^(q_1+...+q_r). Equation (1) bounds the total by floor(width/(2L));
a repeatable cycle would exceed that bound. Finally, a q-block return
at time 2Lq already has all q blocks by time 2L. Strip one, continue
2L maps, and repeat. This factors the return into q one-block returns.

## 5. The exact arithmetic location of the unresolved cases

The frozen odd-base classification writes b=2m+1, N=4m+9. On the
ordinary root orbit w -> -2w mod N, the only possible critical second
sums u+v=b-1 occur at A(k=m) and D(k=m). Their coordinates are

    w_A=3m+6,       w_D=m+3,
    4w_A=-3 mod N,  4w_D=3 mod N.                     (9)

The root coordinate w_0=2m+7 satisfies 4w_0=10 mod N. Therefore, for
every positive odd base, its root cycle has a critical second sum iff

    3 belongs to 5 H_N,
    H_N={+2^j,-2^j mod N: j>=0}.                       (10)

Indeed a critical hit means 10(-2)^t=+/-3; multiplication by two is a
permutation of the finite signed-power subgroup, so this is equivalent
to (10). No primality or invertibility of five is assumed.

Every b=9 mod10 is noncritical: five divides N, so every element of
5H_N is divisible by five and cannot equal three. This is an unbounded
arithmetic conclusion. It is **not yet** an unbounded proof of the
four carry premises for that progression.

In the complete census through 201, the four premises hold exactly in
the 49 noncritical positive bases. All nine critical bases fail premise
3. Bases 51,75,147 additionally admit two width-boundary closures in
(4); the other six have none. Premises 1 and 2 hold in all 58 bases.
The observed equivalence between noncriticality and the complete
obstruction test remains a conjecture beyond the certified census.

Criticality identifies where the earlier argument loses information.
A second sum b-1 transmits an inward carry, allowing different image
prefixes to enter the stationary word. This is a reason to investigate
those bases, not evidence of a growth cycle.

## 6. A literal base-five exception to backward persistence

In base five, S=(3,2,3,6,5,6,5,2). Consider the actual retained-width
integer trajectory

    (558671775,16)
       -> (4533701701,17)
       -> (352267608053,18).

The eight outside pair sums are respectively

    (0,0,1,6,5,6,5,0),
    (1,0,3,6,5,6,5,2),
    (3,2,3,6,5,6,5,2)=S.

Both Q steps are defined. Thus the final word begins S while its Q-image
predecessor does not begin S. This disproves a direct extension of the
base-nineteen backward-persistence lemma to all positive odd bases.
The source width is 16=2L, so this example does not contradict the
proposed depth bound itself. It also establishes no infinite orbit.

## 7. A bounded search in the exceptional base five

A new digit-array census tests all radial sources of retained widths
zero through twelve. For width n there are exactly
`9^floor(n/2) * (5 if n is odd else 1)` radial sources. Every digit split
represented by one source has the same first sum and future Q orbit.
The census therefore covers all finite digit words in this width range.

Across 930,021 radial sources, every orbit terminates within 21 attempted
maps; the largest successful-map count is twenty. No source in the range
has a sixteen-map S growth return. The engine records failure counts
at every attempted map, survivors at maps sixteen and thirty-two, and
growth-return counts. This is a finite search in an unresolved base,
not an extension of the already excluded base-nineteen search and not
a termination proof for arbitrary widths.

The [C++ engine](../scripts/odd_auxiliary_growth_search.cpp) uses literal
low-first digit arrays and retains leading zeros. The independent Python
checker repeats the complete census through width six using integer
arithmetic, verifies all recorded count identities, and keeps its claim
of an independent second *full* census false. The producer compiles and
reruns the complete width-twelve census when reproducing the evidence.

## 8. Evidence, reproduction, and proof boundaries

The [implementation](../lychrelf/odd_auxiliary_growth.py) solves (2)
backwards by enumerating all sixteen inward carry-bit choices and
recovering twice the input sum. Each layer retains all legal edges.
For premise 3, a boolean flag records whether any output symbol differs
from S; the premise holds exactly when no flagged path survives.
This avoids listing up to 2^L possible T words.

The [independent checker](../scripts/validate_odd_auxiliary_growth.py)
enumerates every input sum and carries out both additions forwards.
It rebuilds every layer, every edge, every central closure, the root
patterns, and the critical-coordinate test. The census has 32,256 layer
states and 70,260 edges across the two relations for all 58 positive
odd bases through 201. The base-five exception is independently replayed
using integer arithmetic.

Reproduce from the repository root:

```sh
python3 scripts/probe_odd_auxiliary_growth.py
python3 scripts/validate_odd_auxiliary_growth.py
python3 -m unittest tests.test_odd_auxiliary_growth
```

The [compressed evidence](../results/odd_auxiliary_growth.json.gz) and
[validation report](../results/odd_auxiliary_growth_validation.json)
bind new source files and the frozen predecessor
`results/auxiliary_checkpoint_verification.json`, SHA-256
`659f70e8a32e23fd2cd4cdf484853e726942db2f8413aa9f71354f9c306be8c1`.
All 1,169 non-overview predecessor bindings are rehashed and preserved.
No frozen file is modified. The checker establishes finite carry
premises in the listed bases; Sections 3-4 explain why they imply an
all-width, all-time theorem. These logical implications remain a written
mathematical proof, not a proof-assistant formalization. The unresolved
critical bases and untested larger bases are kept separate from the
proved cases.
