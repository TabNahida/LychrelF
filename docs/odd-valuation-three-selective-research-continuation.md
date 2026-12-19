# Valuation-three tails: selective extinction and coupled obstructions

## Abstract

The preceding valuation-three local theory leaves a length-one branch
whose exact double-predecessor tail admits a one-row description. It is
essential to distinguish useful sufficient extinction criteria from a
universal assertion: the complete base-3507 witness already realizes
a triple predecessor of P1. This continuation uses that obstruction to
separate two research directions. An exact leading-mantissa condition
proves early double-tail extinction and all-width stationary growth
bounds for infinitely many single-critical bases. For general references,
a sharper signed-switch potential and a uniform sublinear exceptional
correction bound improve control of the tail without asserting extinction.
A fourth-row capacity argument explains base3507, while a new unbounded
local survivor refutes the same fixed-window argument in all parameters.

All results concern the retained-width auxiliary reverse-and-add map Q.
They give no new ordinary Lychrel construction and do not classify
arbitrary infinite auxiliary trajectories. The detailed proof notes,
exact controls, and review boundaries are identified below.

## 1. Definitions and what the old witness already prevents

In odd base b, R_n reverses exactly n retained digits. Define

    v=c+R_n(c), Q(c,n)=(v+R_n(v)+1,n+1), if v<b^n.

Leading zeros remain part of the retained width. This is different from
ordinary reverse-and-add n+reverse_b(n). A radial symbol is the sum
of an opposite digit pair. S is the primitive stationary root word of
L radial symbols, and outside S-depth counts consecutive S blocks
from the outermost digits toward the finite center.

Put b=2m+1 and N=4m+9. At valuation three, v2(b+5)=3 and
N=13 modulo32. A critical reference site is A(k=m) or its complementary
D site. The complete interval classification says that a penultimate
word in a necessary chain ending in S is obtained by choosing at each
critical site an interval length from zero through three. With one
critical A, the choices are S,P1,P2,P3. Necessary prefix paths retain
all carry choices but do not impose actual finite-center closure.

The previous checkpoint proves uniform first-site Pre^2(P2) emptiness
and Pre^3(P3) emptiness. For P1 it derives an exact interior tail from
a fixed two-row seed. These are tools, not a proof that the tail always
dies. The [terminal analysis](odd-valuation-three-terminal-row-obstruction.md)
extracts the full base-3507 chain W4->W3->W2->P1->S from its frozen
actual four-map witness. Both Pre^2(P1) and Pre^3(P1) are nonempty
through the full root word. Any universal assertion contradicting that
witness is false, rather than merely an unresolved proof target.

## 2. An infinite selected family where the simpler tail does die

The [mantissa theorem](odd-valuation-three-mantissa-extinction.md) uses

    N_k=7021*2401^k, k>=0,
    b_k=(N_k-7)/2, L_k=696*7^(4k).

The frozen prime-support theorem proves these references positive,
valuation three, and single-critical A. Select k when an integer t
satisfies

    179*N_k<=1024*(3*4^t)<=181*N_k.                 (1)

Write q=3*4^t and j=2t+2. The reference coordinate at even phase
j relative to critical A is N-q. Over the next four columns the exact
coordinates are

    N-q, 2q, N-4q, 8q-N, 3N-16q.

Under (1) these are respectively in classes B,D,D,D,C, with every
reference normalized value inside the domain needed for exact row
deletion. Earlier phases from two onward alternate between B and C.
The root coordinate (N+5)/2 is absent through j+4. This proves the
window is usable, instead of testing a full periodic orbit without
checking its location before the root return.

The older coarse all-history bound already suffices:
S=6j-11=12t+1. Complementing the B history yields the new C-band

    22N+8S+122<=128q<=23N-4S+1, N>=36S+105.

The selected ratio supplies margin3N/8 on both sides. Since t>=5
and N>16*4^t>=432t+141, the size and both margins hold. All earlier
legal boundary histories are included. The tail dies by j+4, giving
complete necessary Pre^2(P1)=empty for every selected base.

The selection has infinitely many solutions. If N=4^u M, 1<=M<4,
condition (1) is exactly

    192/181<=M<=192/179, t=u-2.

The logarithms log_4 N_k form an irrational rotation with step
log_4 2401. Rationality would equate a power of seven with a power
of two. Every tail of the resulting fractional-part sequence is dense,
so the nonempty interior of this mantissa interval is visited infinitely
often. No statistical model or finite census proves this assertion.

The exact integer census through k=1000 finds
167,276,398,507,616,738,847,969. Four controls have full short-tail
reconstruction from all raw seed stacks. Their parameters reach 5707
binary digits, but no full stationary word is generated. Separate
normalized and literal two-row calculations agree at all 15192 saved
frontiers, with 30376 raw row-columns checked and four corruptions
rejected. The two new implementations share an author; they are separate
equation paths, not a claim of independent authorship review.

## 3. Actual finite-center consequence for the selected family

The three exclusions now read

    Pre^2(P1)=empty, Pre^2(P2)=empty, Pre^3(P3)=empty.

Hence every unrestricted four-edge necessary chain into S has penultimate
word S. Full-width conditional first entry takes at most three maps,
and the necessary stationary self-edge excludes loss and later recovery.

For a source of width2L-1, central reflection supplies the first full
necessary edge. Horizons one and two are ruled out by the universal
short-boundary lemma; horizon four by the unrestricted four-edge result.
At horizon three only P3 can be penultimate because P1 and P2 have
no double predecessors. Its odd interval length forces odd terminal
first-carry parity. The source of the edge into P3 has exactly2L digits
and an empty center, requiring equal first carries. This contradiction
excludes every entry from width2L-1, and then every smaller width.

Thus the minimum initial width is2L, attained at time zero. Stripping
S at first entry j<=3 leaves initial residual width n+j-2L, which
is at most n-(2L-3). Strong induction gives

    S-depth>=d>=1 implies n>=2L+(2L-3)(d-1).

The coefficient is positive. Compatible positive stationary-block growth
cycles, including mixed block counts, are excluded for every selected
base. This uses actual center closure and exact padding, not an
assumption that every necessary prefix path is realizable. It does
not assert the entry bound of three is sharp at every selected base.
Two critical sites require extra work: two odd intervals can have even
total terminal parity, so this finite-center argument is single-critical.

## 4. A stronger bound on exceptional history for general tails

The [exceptional-memory theorem](odd-valuation-three-exceptional-memory.md),
with its [independent review](odd-valuation-three-exceptional-memory-review.md),
starts from the same exact P1 seed at phase two. For the lift
2rho=2r+s+hm, separate formal memory s_j^0 from switch corrections:

    s_j=s_j^0+4Z_j,
    Z_j=sum_(q=2)^(j-1)(-1)^(j-1-q)z_q.

A complete affine audit of the changed first two columns gives zero
switches through phase four. The remaining necessary carry automaton
has a two-parity integer potential with sixteen edge inequalities.
Its telescoping sum and complementary inequality prove

    |Z_j|<=floor((j-2)/3),
    |s_j|<=2j-3+4floor((j-2)/3).

The proof bounds signed accumulation. Exceptional events may be only
two columns apart; claiming spacing three would be wrong.

Critical root membership also forces gcd(N,15)=1. Since N=13 modulo32,
the Jacobi symbols of both2 and -2 equal -1. Their orders are both
even, which gives ord_N(2)=ord_N(-2)=L. This works for composite
N and does not require two critical sites or antipodality.

For consecutive exceptional visits with gap k<L, centered coordinates
satisfy 4(2^k-1)w=A modulo N with |A|<=14k+10. The unit reference
coordinate and order equality exclude A=0. Counting only divisible
nonzero A before multiplying by the congruence gcd gives at most
28k+20 starting coordinates. On a nonrepeating segment of n<L columns,
a weighted count yields, for every K>=1,

    |Z_j|<=E<=1+W_K+n/(K+1),
    W_K=14K^2/3+58K/3-48+48/(K+1).

Optimization gives uniform O(n^(2/3)) exceptional correction. This does
not bound the formal memory sublinearly and does not force a fatal
window encounter. Full-period returns are excluded from the capacity
argument precisely because A=0 can then occur.

## 5. Why deeper coupled rows remain a separate route

The terminal note records that the actual reduced second row in base3507
reaches the root at relative phase15 with memory s=-13,h=1 and
normalized value871. Every switch on that saved segment is zero. Thus
the survivor cannot be dismissed as a spurious exceptional history.

The complete four-row frontier at phase10 instead has128 raw stacks
in two normalized branches. Their fourth normalized values are186 and624.
The largest possible output of a raw row is its pending digit plus2m.
The first three rows offer at least3817 or4694, while the fourth row
can accept at most3693 or4131. The strict gaps124 and563 kill the
whole fourth product at phase11. The bit constraints of the coupled
third row differ from those in the surviving triple witness.

This mechanism is not uniform in the same fixed window. For
m=256u+217, u>=22, an explicit four-row path survives from boundary-3
through boundary11. All56 affine row-columns and fourteen reference
columns are legal on the entire half-line. The parameter family intersects
actual single-critical references N=7021^k, k=1 modulo256, k>=257.
Its incoming stack belongs to the reset superset, but full-root
reachability and finite-center closure are not established. It refutes
a fixed-window superset argument without refuting complete-root fourth-
predecessor extinction.

## 6. Evidence boundary and next proof task

The [integration audit](odd-valuation-three-selective-integration-audit.md)
binds the new sources, exact reports, and unchanged predecessor. The
exceptional-memory theorem has separate mathematical review. The
mantissa route has an independently supplied arithmetic assessment and
separate-equation complete raw controls; a separate end-to-end review
of its new infinitude-to-growth composition is not recorded at creation.
The terminal package independently checks local columns and uses the
frozen complete frontier as a premise, without replaying its old search.

These distinctions guide the next step. The selective result supplies
infinitely many solved valuation-three references, while base3507 proves
that a universal two-row route is impossible. General progress requires
control of coupled deeper rows or a stronger characterization of which
reset stacks are reachable from full roots. A single fixed local window
cannot settle that problem either. No new ordinary Lychrel construction
follows from this continuation; earlier constructions remain valid.
