# Exact center padding in base nineteen

## 1. Results and scope

The two eventually periodic base-nineteen rays from
[eventual temporal buffers](eventual-temporal-buffers.md) admit an exact
finite-center identity for every number of tail blocks. This closes a
specific limitation of the earlier two-tail growth query: its eight
six-map transitions now lift to every positive tail count.

The center, while its boundary matches the tail, is conjugate by digit
complement to a different partial map Q. A three-pair stationary block
for Q has its own exact padding identity. Therefore a verified center
growth cycle for Q would produce an infinite compressed plateau from
one finite base-nineteen seed. No such cycle is established here, and
no ordinary Lychrel number is asserted.

The distinction between P and Q is essential. Q moves the increment to
the second addition. Neither map discards leading zeros. Their partial
domains and their finite trajectories are different.

## 2. Definitions and the all-tail-count identity

All words have retained widths. Let R_m reverse exactly m base-nineteen
digits, including leading zeros. The compressed plateau is

    H=r+R_m(r)+1,
    P(r)=H+R_m(H), width m+1, provided H<19^m.

Use the two 17-pair heads

    A0=16,27,27,19,21,27,15,13,22,21,12,11,8,12,23,13,36
    A1=16,33,35,20,8,23,30,22,16,12,12,11,20,23,15,18,27

and the common tail B=(20,13,27). A radial description A_j B^k [r]
means any legal split of these opposite sums around the literal center
r. Its width is 34+6k+m. Equality of radial descriptions means equality
of their pair sums and remaining center, not equality of arbitrarily
chosen exterior digit splits.

For every k>=1, phase j in {0,1}, and finite center (r,m), put

    M=19^m,
    e,h=divmod(r+R_m(r)+1,M),          e in {0,1}.

Then the outer map is defined and

    P(A_j B^k [r])
      = A_(1-j) B^(k-1) (20,13,26+e)
          [h+R_m(h)+(16+e)M].                         (1)

The new center has width m+1. Its value is less than 19M, including
when the inner second addition carries. Empty centers are included:
m=0 gives e=1,h=0 and new center 17 at width one. The formula is
independent of j and k except for the displayed exterior patterns.

In particular, when the inner incremented sum overflows, e=1, every
B block is preserved. Define the partial center map

    G(r,m)=(17M+h+R_m(h),m+1),
    h=r+R_m(r)+1-M,     domain h>=0.                  (2)

The upper bound h<M is automatic. A G step therefore transports the
entire exterior A_j B^k to A_(1-j) B^k. An inner nonoverflow, e=0,
instead changes the last tail sum from 27 to 26; it is a specified
boundary defect, not failure of the outer P map.

## 3. Proof by normalized block addition

Write L=17+3k and let p be the input radial prefix A_j B^k. Define its
unnormalized low and high sum polynomials

    U=sum p_i*19^i,
    V=sum p_i*19^(L-1-i).

For every exterior split, literal reversal gives

    W+R_(m+2L)(W)+1
      = U+1 +19^L*(r+R_m(r)) +19^(m+L)*V.            (3)

We establish, for every k>=1,

    U+1=19^L+alpha,       0<=alpha,V<19^L,
    D=alpha+R_L(V),       D+19^(L-1)<19^L,
    V+R_L(alpha)=19J+16,  0<=J<19^L.                 (4)

Also V has last digit 8, so

    R_L(V+e)=R_L(V)+e*19^(L-1).                      (5)

The constants below are digit lists in least-significant-first order.
The notation C^t repeats the list C exactly t times; juxtaposition
concatenates lists. These are identities in actual normalized digits,
not uncarried coefficient lists.

| j | alpha head a_j (17 digits) | V head v_j (17 digits) |
| --- | --- | --- |
| 0 | 17,8,9,1,3,9,16,13,3,3,13,11,8,12,4,14,17 | 18,14,4,13,8,11,12,2,4,14,15,8,3,1,9,9,17 |
| 1 | 17,14,17,2,9,4,12,4,17,12,12,11,1,5,16,18,8 | 9,0,16,4,2,12,12,12,16,3,12,5,9,1,17,15,17 |

Then

    digits(alpha)=a_j (2,14,8)^k,
    digits(V)=(8,14,1) (9,14,1)^(k-1) v_j.          (6)

For U+1, the head leaves carry one. A tail block read low to high has
input sums (20,13,27); starting with carry one it produces (2,14,8)
and returns carry one. For V, the first reversed block (27,13,20)
starts with carry zero and produces (8,14,1), ending with carry one.
Every further block produces (9,14,1), again ending with carry one.
The two reversed-head computations producing v_0 and v_1 finish with
carry zero; the direct-head computations producing a_0 and a_1 leave
carry one, as required by the tail induction. This proves (6) and the first line of (4) for arbitrary k by induction.

The normalized digits of D and J are

    digits(D)=d_j (t_j,9) (18,3,9)^(k-1) (17),
    digits(J)=(9,4,17)^(k-1) q_j,                    (7)

with the following finite constants:

| j | d_j (17 digits) | t_j | q_j (20 digits) |
| --- | --- | ---: | --- |
| 0 | 15,18,18,2,6,17,12,9,8,5,6,4,17,6,9,9,17 | 4 | 9,4,16,10,9,6,17,3,7,6,7,8,13,18,6,2,18,17,15,1 |
| 1 | 15,11,16,4,18,9,5,8,14,6,6,5,4,9,13,0,18 | 3 | 9,4,17,18,13,10,3,4,6,6,15,8,5,10,18,3,15,11,16,1 |

Here is the carry induction behind (7). In alpha+R_L(V), the fixed
head addition leaves carry one for j=0 and zero for j=1. The first
following column is therefore 2+1+carry=t_j. Every nonfinal tail
block has remaining totals 14+14 and 8+9+1, producing digits 9,18
and returning carry zero; subsequent first columns are 2+1=3. In
the final block the last sum is 8+8+1=17. There is no terminal carry.
Thus the highest digit of D is 17, and adding 19^(L-1) still fits.

For V+R_L(alpha), its first column is 8+8=16. The next columns
14+14 and 1+2+1 produce 9,4 and leave carry zero. Additional blocks
produce 17,9,4 with the same carry state. The final fixed head
addition supplies the remaining entries of q_j. Dividing by 19
removes precisely the initial digit 16. This proves the last line
of (4) and the formula for J without a finite bound on k.

Pairing the L low digits D with the L high digits J in reverse order
gives A_(1-j) B^(k-1) (20,13,26). The first 17 pairs are the displayed
opposite phase head. The next first pair is t_j plus the third entry
of q_j, giving 20 in both phases; the next pair is 9+4=13. Every
nonfinal third pair is 18+9=27, and the final one is 17+9=26.
Subsequent first pairs are 3+17=20. This verifies the pairing for
arbitrary k, including k=1 with no repeated interior triple. Adding
e*19^(L-1) changes only its last pair sum, to 26+e.

Substitute r+R_m(r)+1=eM+h into (3). Its normalized first-addition
blocks are alpha, h, V+e. They all fit their widths, so the outer P
map exists. Adding the reversal and using (4)-(5) gives

    P(W)=D+e*19^(L-1)
         +19^L*(h+R_m(h)+(16+e)M)
         +19^(m+L+1)*J.                                (8)

The center is at most (18+e)M-2<19M, so it fits width m+1 and does
not affect J. Equations (7)-(8) prove (1) for all finite centers and
all tail counts. The graph profiles observed in discovery are a
separate check; the proof does not infer a finite center from a
necessary graph path.

## 4. A complemented auxiliary map

Let c=M-1-r. Reversal commutes with digit complement. Then

    r+R_m(r)+1 = 2M-1-(c+R_m(c)).

The domain of G is exactly s=c+R_m(c)<M. Its internal h equals
M-1-s, and therefore

    19M-1-G(r,m) = s+R_m(s)+1.

Define

    Q(c,m)=(s+R_m(s)+1,m+1),
    s=c+R_m(c),               domain s<19^m.          (9)

Digit complement conjugates G to Q with identical source domains.
The first addition has initial carry zero and the second initial carry
one. A hypothetical infinite Q orbit consequently gives an infinite
P orbit from A0 B^k [complement(c)] for any fixed k>=1. This is a
one-way implication established by the exterior identity; no converse
about arbitrary P orbits is claimed.

## 5. Exact stationary padding for Q

Let S=(16,23,9), the digitwise radial complement of B. For any center
c of width m write

    e,h=divmod(c+R_m(c),19^m).

The exact identity is

    Q(S [c])=(16,23,9+e)
                [h+R_m(h)+1+e*19^m],                 (10)

with output center width m+1. The exterior Q step always exists.
For e=0 this is Q(S[c])=S[Q(c)]. For e=1 the inner Q map fails,
but the enclosing block absorbs that failure and its last sum becomes
10. Hence this padding is not an equivalence of source domains.

For a direct proof, the low and high sum polynomials of S are
A=3702 and B=6222 at width three. Put K=19^3=6859. Exact arithmetic gives

    A+R_3(B)+1 = K+186,
    B+R_3(A) = 19*636,
    R_3(B+e)=R_3(B)+361e.

The low output flank is 186+361e, the high flank is 636, and their
opposite sums are (16,23,9+e). The low-flank carry is one; the high
sum's final digit is e. Their center contribution is exactly the
one in (10). All blocks fit, including the empty center.

## 6. Growth returns that really can be repeated

Centers in this section are fixed-width radial classes: opposite-pair
sums, together with the central digit when the width is odd. For any
fixed width, c+R_m(c) depends only on this data. Therefore Q's domain
and its entire literal output depend only on the radial class of c.
The same holds for G. This makes the use of radial classes exact:
different digit splits of one source class have identical outputs
after the first map. Equality of the residual center in a growth
return means equality of its radial class.

Suppose t=6q actual Q maps take a width-m radial center C to S^q C'
with the same residual width m. Since (10) transports every additional
S block whenever its inner map is defined, for every k>=0,

    Q^(6q)(S^k C)=S^(k+q) C'.                         (11)

To justify repeated use, apply (10) once for each exterior S block
at each of the 6q steps. Its e=0 branch applies because the underlying
center trajectory was required to exist at every step. This proves
(11) by induction on the step count and on k. At the end, equality of
residual radial classes supplies the next edge's source independently
of its chosen digit split.

A directed cycle of such exact center edges, allowing fixed edge
lengths with q>=1, therefore proves indefinite continuation from one
finite Q seed. By Section 4 it would also prove an infinite base-nineteen
compressed plateau. This sufficiency statement is proved; no such
cycle is supplied here.

The eight earlier six-map growth transitions are genuine G transitions
throughout, not just returns helped by a fixed exterior. Their source
radial triples lie in

    {20,29} x {4,13} x {27,36},

and G^6 gives B followed by the common center (26,12,19). Complementing,
the Q source triples lie in

    {16,7} x {32,23} x {9,0},

and Q^6 gives S followed by (10,24,17). Literal arithmetic verifies all
six maps in each case. Thus (11) and (1) lift all eight transitions to
every original tail count, closing the old fixed-count limitation.
The common target is not one of those eight sources, so these edges
alone do not make a growth cycle.

An exhaustive Q six-map query through center width eight finds 8,64,124
edges at widths six, seven, eight, respectively, and zero below width
six. All these finite graphs are acyclic, and every chain has at most
one edge. The scope is this six-map return relation at these widths.
An 18-map return adding three blocks need not pass through a six-map
return, so this computation does not exclude it.

## 7. Modular restrictions on growth edges

Modulo 18, Q(c)=4c+1. Six maps give

    Q^6(c)=10c+15 mod18.

One S block adds digit sum 48. Therefore a six-map growth edge C->C'
satisfies

    c'=10c+3 mod18.                                    (12)

Every target is odd, and modulo nine the residue increases by three.
Every cycle in this fixed-width growth relation has length divisible
by three. For q>=1, iterating the six-map affine formula gives

    Q^(6q)(c)=10c+6q+9 mod18,

because 10^2=10 modulo18. Padding q copies of S adds 48q=12q modulo18.
A same-center return must therefore satisfy

    9c=6q-9 mod18.

The left side is either zero or nine; the right side can have either
value only if 3 divides q, and then it is nine. Thus a same-center
return requires q divisible by three and an odd center value. These
are necessary restrictions, not sufficiency claims.

Odd center widths permit a stronger filter. Modulo 360=19^2-1,
reversal at odd width preserves value; at even width it multiplies by
19. Thus a Q step has affine form 4c+1 at odd width and 40c+1 at even
width. The two-step map from odd width is 160c+41. Its third iterate
gives

    Q^6(c)=280c+321 mod360.

For odd center width, opposite positions have the same parity, so
radial sums determine the residue independently of the digit splits.
Padding one S block moves the center by three digits, multiplying it
by 19^3=19 modulo360. The exterior contributes 16+19*23+9=102 modulo360.
Hence one S block acts as c->19c+102 modulo360.
Consequently every odd-width six-map growth edge satisfies

    c'=280c+201 mod360,
    c'=1 mod40,          c'=c+3 mod9.                  (13)

The residue-one condition modulo40 applies to every odd-width growth
target. For a same-center return adding q blocks, modulo18 first forces
3|q. Since 280^2=280 modulo360, the q-fold six-map multiplier is 280
for every q>=1. Its constant is 321+240(q-1) modulo360 and is therefore
81 when 3|q. The padding map has sixth iterate equal to the identity
modulo360, and its third iterate is 19c+342. Thus, when 3|q, padding
is 19c+342 for odd q and c for even q. Equating the evolved and padded
residues gives, respectively,

    261(c-1)=0 mod360,       or       279(c-1)=0 mod360.

Both coefficients have greatest common divisor nine with 360. Dividing
by nine leaves a coefficient coprime to 40, proving c=1 modulo40.
The even-center-width case cannot use radial data alone modulo40,
because opposite positions then have opposite parity. No such filter
is asserted for even width.

## 8. Solver exploration and unresolved work

The durable diagnostic record is
[center_growth_constraints_diagnostics.json](../results/center_growth_constraints_diagnostics.json),
produced from [center_growth_constraints.py](../lychrelf/center_growth_constraints.py).
It records the exact query digest, source hashes, solver version, timeout,
and response for each width. The recorded library is libz3.so.4,
version 4.8.12.0. In the base-six row, S0 denotes the phase-zero block
from [senary center dynamics](senary-center-dynamics.md). The current
results are:

| Family and return relation | Center widths | Response | Per-query solver limit |
|---|---|---|---|
| Base six, 48 P maps from S0 C to S0^2 C | 8,12,16,20,24,32,48,64,96 | UNKNOWN | 5 seconds |
| Base nineteen, 18 Q maps from C to S^3 C | 0,1,2,4,6,8,10,12,16,20 | UNSAT | 8 seconds |
| Base nineteen, 18 Q maps from C to S^3 C | 24,32 | UNKNOWN | 8 seconds |

These are solver responses, not independently certified mathematical
exclusions. Every row records `unsat_independently_certified=false`.
UNKNOWN gives no exclusion, and the artifact explicitly keeps both
`solver_unsat_used_as_mathematical_proof` and `unknown_used_as_exclusion`
false. The timeout is a solver setting; total wall time can include
parsing and other overhead beyond it. No SAT result is present.

The model encodes every addition column and retains leading zeros.
Each digit is constrained to lie in 0 through b-1, and each carry is
a Boolean. The first addition has initial carry one for P and zero
for Q; its terminal carry is forced to zero, which is exactly the
respective source-domain condition. The second addition has initial
carry zero for P and one for Q; its terminal carry becomes the new
leading digit. For the empty Q source, the second addition's initial
carry is itself that leading digit, giving Q(empty)=1 at width one.

The four-bit base-six equations cannot wrap: either side of a legal
column equation is at most 11, below 16. The six-bit base-nineteen
bound is 37, below 64. The final opposite-pair equations have even
smaller maxima, 10 and 36. Thus the bit-vector equalities represent
the integer carry equations exactly over the asserted digit ranges.

The source center is represented by one canonical digit split per
radial class: for each opposite pair, the high digit is zero or the
low digit is b-1. This represents every pair sum from zero through
2b-2 uniquely, using low=min(sum,b-1) and high=max(sum-(b-1),0).
The radial-class property from Section 6 makes this reduction lossless
for the stated search. Final centers are equated to their source by
opposite sums and, at odd width, by the central digit. Consequently
these queries seek repeatable radial growth returns; they do not
require an arbitrary chosen digit split to return literally.

A future SAT result must be replayed using exact retained-width
integer arithmetic. The implementation already performs that replay
before recording `sat_model_replayed=true`, verifying every partial
map and the final radial return. An UNSAT response still requires an
independently checked proof before becoming an exclusion theorem.

Next targets are longer or wider exact Q growth cycles, a proof that
exploits its image restrictions, and analogous head embeddings in other
odd bases. Neither a stationary carry ray nor arbitrary finite buffers
settles infinite survival of one finite seed.

## 9. Executable evidence and reproduction

The implementation is
[nineteen_center_padding.py](../lychrelf/nineteen_center_padding.py).
Its [certificate](../results/nineteen_center_padding_certificate.json.gz)
stores both finite head tables, all returning carry-block computations,
the exact two-branch constants, the eight complete G and Q trajectories,
every growth edge, and the declared finite-control scope. Sample tail
counts are sanity checks; the closed carry-state calculation and
Section 3 supply the induction for unbounded k.

The [independent validator](../scripts/validate_nineteen_center_padding.py)
does not import the producer's arithmetic. It reconstructs the head
and tail additions, replays the certificate's 17,032 radial padding
controls and 1,000 deterministic arbitrary-split controls, and adds
34,064 controls using both endpoint exterior splits. Its separate
literal-center checks include 7,240 conjugacy cases and 14,480 wrapped
Q cases. Empty centers, both inner overflow branches, and both phases
are included. These finite controls check the implementation; they
are not substitutes for the universal block proof.

The exhaustive growth comparison runs
[digit-array addition](../scripts/nineteen_center_growth_search.cpp)
and [literal integer reversal](../scripts/verify_nineteen_center_growth.cpp)
on all 2,915,361 radial inputs through width eight. The validator
compares all survivor counts and all 196 edge pairs, independently
replays those edges, and rebuilds their acyclic graph structure.
The integer implementation's last first addition has width at most 13.
Every intermediate sum is below 2*19^13, and the largest stored power
is 19^14=799006685782884121, below 2^64. Thus unsigned arithmetic
does not silently wrap within the declared scope.

The [validation report](../results/nineteen_center_padding_validation.json)
binds the certificate and frozen predecessor. Source hashes bind the
proof, arithmetic implementations, both C++ programs, tests, and solver
diagnostic inputs. Rejection tests deliberately corrupt a head digit,
returning carry, trajectory, growth edge, modular restriction, or scope
flag. They also verify that an underconstrained SAT answer fails the
literal return check rather than being recorded as a valid witness.

Run from the repository root:

```sh
python3 scripts/probe_center_growth_constraints.py
python3 scripts/certify_nineteen_center_padding.py
python3 scripts/validate_nineteen_center_padding.py
python3 scripts/run_center_padding_tests.py
python3 scripts/audit_center_padding_checkpoint.py
python3 scripts/assemble_center_padding_checkpoint.py
python3 scripts/verify_center_padding_manifest.py
```

The first command is optional when the saved diagnostic artifact is
present and needs the system Z3 shared library. Its answers near a
timeout and its timings can vary; no theorem depends on those answers.
The exact producer and complete validator require Python and a C++17
compiler. The validator's `--skip-cpp` option reports only a partial
replay and cannot write the full validation artifact.

Regeneration changes artifact hashes, including timing-dependent
diagnostics. To verify an existing frozen checkpoint without rewriting
it, run only `verify_center_padding_manifest.py`. The new checkpoint
preserves all 1105 non-overview bindings of the preceding center
checkpoint; README and the experiment log are its only revised bound
files. This is a research progress checkpoint, with the overarching
existence question still open.
