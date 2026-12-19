# A finite spatial monoid for exact inner carry provenance

## Result and scope

An entire retained inner word has an exact six-bit summary for two
successive reverse-sums with arbitrary incoming carries. Adding an
outer radial pair acts on this summary by a fixed transformation.
For odd bases these transformations generate a monoid of exactly
twenty elements. Every transformation has a representative of at most
three radial pairs, including in base three.

The attainable summaries depend on width parity and b modulo four:
over all positive even widths there are eleven; over all odd widths
there are eleven for b=1 modulo four and thirteen for b=3 modulo four.
The empty word contributes one additional summary. The union thus
has twelve or sixteen summaries, respectively.

For the narrower observation used by an ordinary Q boundary test—first
sum overflows, or otherwise the final second carry—the exact minimal
quotient has only three states and a six-element transformation monoid.
These are different observation semantics; sixteen is not asserted
minimal for that narrower problem.

Both summaries are spatial. Neither evolves autonomously under Q:
two same-width centers with the same full summary can have different
summaries after their next defined Q maps. A uniform counterexample is
given below. The finite monoid therefore preserves an actual center's
boundary behavior at one time, including neutral chains, but does not
replace actual temporal center provenance by a finite-state orbit model.

## 1. Definition and exact composition

Fix b>=3 odd. Let C be a retained word of width w, value c, and let
B=b^w. For alpha in {0,1}, write

    c+R_w(c)+alpha = epsilon_alpha*B+V_alpha,
    0<=V_alpha<B.

For beta in {0,1}, put

    eta_(alpha,beta)=floor((V_alpha+R_w(V_alpha)+beta)/B).

All six quantities are bits. In fixed order, define

    Phi_C=(epsilon_0,eta_00,eta_01,epsilon_1,eta_10,eta_11).    (1)

At width zero, B=1 and the reduced V is zero, giving

    Phi_empty=001101.                                      (2)

The empty case is important for even-width words; it is not assigned
the summary of a width-one zero digit.

Wrap C in two digits with radial sum A, 0<=A<=2b-2. The split of A
between those digits does not matter. For each outer incoming alpha,
compute

    gamma=floor((A+alpha)/b), l=(A+alpha) mod b,
    e=epsilon_gamma,
    h=(A+e) mod b, epsilon'_alpha=floor((A+e)/b),
    U=l+h.

For each outer second incoming beta, compute

    delta=floor((U+beta)/b),
    eta'_(alpha,beta)=floor((U+eta_(gamma,delta))/b).           (3)

Equations (3) define a transformation W_A with Phi_(A[C])=W_A(Phi_C).
They are sufficient even when a first sum overflows: its residue and
outgoing carry are both retained. Thus this composition does not
silently restrict to centers whose inner Q map is defined.

Proof: the low first column sends carry gamma into C and emits l.
The exact inner first computation emits V_gamma and carry e. The high
first column emits h and epsilon'_alpha. In the second addition both
outside columns have sum U. The low one sends delta into the inner
second computation, whose exact outgoing carry is eta_(gamma,delta).
The high column then gives (3). Every bit used belongs to the same
literal inner word and the same first-carry branch.

Applying (3) successively from the actual center outward proves exact
composition for any radial word. This is a deterministic refinement of
the earlier neutral-run scan: it retains both first-carry branches and
their coupled second-carry responses instead of allowing independent
boundary bits.

## 2. Nine parameter-independent wrapper actions

Write b=2m+1 and abbreviate a table as (e0,p0;e1,p1), where p0 and p1
are two-bit rows. Define four constant maps by their constant values:

    Z=000000, L1=011011, H0=100100, H1=111111.

Define the remaining five maps as follows:

    L-: if e0=0 return Z; otherwise (0,00;0,p0).
    L+: if e0=0 return (0,p0;0,11); otherwise L1.
    H-: if e1=0 return H0; otherwise (1,00;1,p1).
    H+: if e1=0 return (1,p1;1,11); otherwise H1.
    N:  (e0, p0 if e0=1 else 11; e1, 00 if e1=1 else p1).

Every outer sum belongs to exactly one row of this table:

| Radial sum A | Action |
| :--- | :--- |
| 0 through m-2 | Z |
| m-1 | L- |
| m | L+ |
| m+1 through 2m-1 | L1 |
| 2m | N |
| 2m+1 through 3m-1 | H0 |
| 3m | H- |
| 3m+1 | H+ |
| 3m+2 through 4m | H1 |

To derive this unbounded table, first suppose A<=b-2. Both outer
alpha choices send gamma=0 into C and have outgoing first carry zero.
With e=e0 and z=2A+e, their outside second sums are z and z+1.
When z<=b-3 all new second carries are zero; when z>=b they are all
one. At z=b-2 the new rows are (00,p0), and at z=b-1 they are
(p0,11). Parity puts these two exceptional values at A=m-1,e=1 and
A=m,e=0, respectively. This yields the first four action rows.

For A>=b, both gamma choices equal one and both outgoing first carries
equal one. The same argument with z=2(A-b)+e1 gives the last four
rows. At A=b-1, direct substitution in (3) gives N. In particular

    N squared = N.                                         (4)

An arbitrarily long nonempty neutral radial run therefore has the same
boundary action as one neutral pair. This identity concerns carry
behavior, not retained width or the subsequent Q trajectory.

At b=3, m=1, the four constant intervals in the table are empty. The
five remaining actions still generate the constants:

    Z=(L-) squared, L1=N L+, H0=N H-, H1=(H+) squared.        (5)

Products are written outermost action first, so the rightmost acts first.
Thus base three is included without pretending that its empty intervals
contain a radial sum. Even bases are outside this classification.

## 3. Complete attainable-table classification

The eleven positive-even tables form the set

    E={000000,000011,001011,011000,011011,011100,
       100100,100101,100111,111100,111111}.                 (6)

Over all odd widths and b=1 modulo four, the attainable set is also E.
Over all odd widths and b=3 modulo four it is

    O={000000,000001,000011,011000,011001,011011,011100,
       100100,100111,101100,101111,111100,111111}.          (7)

Each of E and O is closed under all nine actions. Every action sends
the empty summary (2) into E. These are finite identities on the
explicit bit sets, audited by the companion and recorded in its
complete transition data.

For an odd center digit d, the seed table is obtained directly from
V_alpha=(2d+alpha) mod b. The complete seed partition is:

| Base | Digit d | Table |
| :--- | :--- | :--- |
| b=4q+1, q>=1 | 0..q-1 | 000000 |
| same | q | 001011 |
| same | q+1..2q-1 | 011011 |
| same | 2q | 011100 |
| same | 2q+1..3q-1 | 100100 |
| same | 3q | 100101 |
| same | 3q+1..4q | 111111 |
| b=4q+3, q>=0 | 0..q-1 | 000000 |
| same | q | 000001 |
| same | q+1..2q | 011011 |
| same | 2q+1 | 011100 |
| same | 2q+2..3q+1 | 100100 |
| same | 3q+2 | 101111 |
| same | 3q+3..4q+2 | 111111 |

Empty ranges are omitted, including at b=3 and b=5. The table follows
by comparing 2d+alpha with b and then 2V_alpha+beta with b; it is an
unbounded arithmetic partition, not a sampled list of bases. Closure
and inward induction now prove that no other summaries occur.

Here are uniform attainability constructions, including the small bases.
Let C_d denote the one-digit center d, and let a wrapper named by its
radial sum act as W_A. For positive even width use the actual seeds

    Z=W_0(empty), Q=W_m(empty), M=W_(2m)(empty),
    R=W_(3m)(empty), J=W_(3m+1)(empty).

Their tables are 000000,001011,011100,100101,111111. The other six
tables in E are obtained as W_m(Z), N(Z), N(Q), W_b(Z),
W_(3m+1)(Z), N(J), respectively 000011,011000,011011,100100,
100111,111100. These words have width at most four.

For odd width with b=4q+1, replace those five seeds by
C_0,C_q,C_m,C_(3q),C_(2m), which have the same respective tables.
The same six constructions supply E at odd width.

For b=4q+3, use actual words with tables

    Z=W_0(C_0):000000, P=C_q:000001, M=C_m:011100,
    R=C_(3q+2):101111, J=W_(4m)(C_m):111111.

Then W_m(Z), N(Z), N(P), N W_m(Z), W_b(Z), W_(3m+1)(Z), N(R),
and N(J) supply the other eight tables of O. These recipes work at
q=0 and have width at most seven. Thus closure is an exact attainable
classification, rather than merely a containing state set.

The empty table 001101 cannot reoccur at positive width. More generally,
if epsilon0=0 and epsilon1=1, then c+R(c)=b^w-1. At positive width,
V0=b^w-1 gives eta00=eta01=1, while V1=0 gives eta10=eta11=0.
The resulting table is 011100, not 001101.

## 4. Exactly twenty spatial transformations

On the complete applicable table set, the following twenty words are
distinct transformations, indexed from zero:

    0:I       1:Z       2:L-      3:L+      4:L1
    5:N       6:H0      7:H-      8:H+      9:H1
    10:L+ Z   11:N Z    12:H+ Z   13:N L-   14:H+ L-
    15:L- H+  16:N H+   17:N H1   18:N H+ L-  19:N L- H+.

Here is complete left multiplication by generators in the order
Z,L-,L+,L1,N,H0,H-,H+,H1. Each row lists the resulting normal-form
indices, so this table explicitly proves closure:

| Form | Generator products |
| ---: | :--- |
| 0 | 1,2,3,4,5,6,7,8,9 |
| 1 | 1,1,10,4,11,6,6,12,9 |
| 2 | 1,1,10,4,13,6,6,14,9 |
| 3 | 1,1,3,4,4,6,6,9,9 |
| 4 | 1,1,4,4,4,6,6,9,9 |
| 5 | 1,2,4,4,5,6,6,8,9 |
| 6 | 1,1,4,4,6,6,6,9,9 |
| 7 | 1,1,4,4,6,6,7,9,9 |
| 8 | 1,15,4,4,16,6,12,9,9 |
| 9 | 1,10,4,4,17,6,12,9,9 |
| 10 | 1,1,10,4,4,6,6,9,9 |
| 11 | 1,1,4,4,11,6,6,12,9 |
| 12 | 1,1,4,4,6,6,12,9,9 |
| 13 | 1,1,4,4,13,6,6,14,9 |
| 14 | 1,2,4,4,18,6,12,9,9 |
| 15 | 1,1,10,4,19,6,6,8,9 |
| 16 | 1,15,4,4,16,6,6,9,9 |
| 17 | 1,10,4,4,17,6,6,9,9 |
| 18 | 1,2,4,4,18,6,6,9,9 |
| 19 | 1,1,4,4,19,6,6,8,9 |

The companion records every transformation's complete output vector.
They are pairwise distinct already on E, so the distinction does not
depend on the empty word or on mixing width parities. This proves
exact cardinality twenty, rather than an upper bound.

For b>=5 each generator is realized by one radial sum. At b=3,
substituting (5) still leaves representatives of at most three actual
pairs: the forms involving a constant need at most one additional
wrapper, and the other forms already use only the five available
actions. The companion independently enumerates all available words
of length at most three and obtains exactly twenty transformations.

This normal form preserves every six-bit boundary experiment on every
inner center. It does not preserve retained width, represented value,
emitted digits, or future iterations when it replaces a long wrapper
word by a short representative.

## 5. The ordinary boundary observation has only three states

If the only observation is first-sum failure, or otherwise the final
second carry with initial alpha=0,beta=1, define

    Z: epsilon0=0, eta01=0;
    O: epsilon0=0, eta01=1;
    X: epsilon0=1.

The symbols Z,O,X here name quotient states, not all six bits. Substituting
the nine actions gives an exact quotient without any further refinement:

| Outer radial sum | Images of Z,O,X |
| :--- | :--- |
| A<=m-1 | Z,Z,Z |
| A=m | Z,O,O |
| m+1<=A<=2m-1 | O,O,O |
| A=2m | O,O,X |
| A>=2m+1 | X,X,X |

The three states already have different immediate observations and are
attainable, so three is minimal for this specified semantics. Their
transformation monoid consists of identity, the three constant maps,
and the two idempotents (Z,O,O) and (O,O,X): exactly six maps.
Their two mixed products are the constant-O map.

This quotient can decide the definedness of a complete word's ordinary
Q and its final retained digit by an inward-to-outward scan. It does
not answer all four incoming-carry queries or emit all exterior digits.
In particular, it cannot replace the full table in a procedure that
needs the carry responses at multiple interior boundaries.

## 6. A uniform obstruction to temporal closure

Let b=16t+3 with t>=1, so m=8t+1. The two width-one centers

    C=0, D=2t

both have Phi=000000. For D, the largest tested second numerator is
2(4t+1)+1=8t+3<b, proving all its bits zero; the claim for C is immediate.
Both ordinary Q maps are defined, and their literal width-two outputs are

    Q(C)=[1,0], Q(D)=[8t+1,0]=[m,0].

The first output has summary 000000, while the second has 001011,
by the exact wrapper actions on the empty center. Their ordinary
observations differ too: Z versus O. Therefore neither the six-bit
summary nor the three-state quotient has a well-defined autonomous
Q transition, even when source widths and their parity agree.

Computing a summary from an actual center and composing actual radial
pairs is exact. Replacing the center by an arbitrary same-summary word
between time steps is not justified. This distinction prevents a new
version of the earlier free-boundary-carry false positive.

## 7. Evidence and relation to the previous transducers

The raw carry transducers already describe each individual addition
column. The new usable refinement is the exact summary of a whole
finite center with all incoming choices coupled, its complete parity
classification, and the twenty-element spatial composition algebra.
Neutral-run guards are no longer necessary for this boundary calculation;
the literal center determines a summary before any wrapper is applied.

The companion is
[verify_inner_carry_summary_monoid.py](../scripts/verify_inner_carry_summary_monoid.py),
with [complete report](../results/inner_carry_summary_monoid.json).
Its parameter-free finite algebra verifies the closed state sets,
the twenty output vectors and multiplication table on four applicable
bases of states, the base-three exception, and the observation quotient.
The all-base content follows from the explicit threshold derivation
and center partitions in Sections 2-3.

Independent whole-integer controls check 2060 literal centers, 37548
wrapped words, 138688 numerical-versus-symbolic actions, and 1568
attainment recipes. They include base three and very large parameters;
they supplement rather than replace the unbounded derivation.

```sh
python3 -B scripts/verify_inner_carry_summary_monoid.py
```

No historical producer or inherited test suite is replayed. Even bases,
universal stationary return exclusion, and an autonomous finite-state
description of Q trajectories are not claimed. These remain auxiliary
carry results, not an ordinary Lychrel construction.
