# Odd-root windows compatible with the actual centered memory band

## Result and scope

For every finite radius W>=2, infinitely many members of the qualifying
family

    N=6661^k, b=(N-7)/2, m=(N-9)/4,
    u=6661^(k-1), L=2220u, P=1110u

have a legal raw pulse-tail window of radius W around their compulsory
odd signed-root visit. The local path can be annotated with memory s_q
that satisfies, at **every** phase q in the window,

    s_q=s_q^0+4Z_q,
    |Z_q|<=floor((q-2)/3),
    |s_q|<=2q-3.                                      (1)

Here s_q^0 is the actual deterministic formal memory obtained from the
critical seed, not a freely substituted center. The paths therefore
satisfy both the centered correction band and the older absolute
linear bound, as well as the phase-dependent modulo-four class.

This strengthens the earlier [odd local-window construction](odd-pulse-root-window.md),
which did not establish centered compatibility. It proves that the listed
conditions alone cannot force extinction in a universal fixed-radius
root window, even on qualifying reference cycles. The construction
does not provide a path from the critical seed to the local window.
Its chosen correction need not be realizable by any preceding raw
history. It neither disproves uniform tail extinction nor proves an
ordinary Lychrel number.

The argument is unbounded and uses no estimate of an enormous quotient
digit count. Its key modification is to translate the local memories
and normalized values by alternating constants, then choose that
translation within the true centered band. A strictly positive
geometric margin follows from the ratio of P to m in this family.

## 1. Frozen prerequisites and notation

The baseline is `results/root_window_checkpoint_verification.json`,
SHA-256
`9c498b82c2fe2c9840716b75820343c7bc33fe669e498ea101708c5fdbd1d80e`.
No file bound by that checkpoint is modified by this package.

The [root-window theorem](odd-pulse-root-window.md), Sections 4-5,
proves the following facts. For p=6661, every p^k has stationary-positive
root dynamics of order 2220*p^(k-1), exactly two critical sites, and
odd relative phases for both signed roots. For each W>=2 there is one
exponent class modulo 2^W for which

    p^k=21 modulo 2^(W+2).                             (2)

Its members have k=1 modulo four, m=3 modulo 2^W and valuation two.
This class contains arbitrarily large positive k. The same theorem
constructs a positive-root local path, written here with relative
offset j in [-W,W], whenever

    m>=20*2^W+64W+256.                                 (3)

Write its normalized values, memories and odd heights as
rho_j^*, s_j^*, h_j^*. At the root, s_0^*=-1 and h_0^*=1. Its
selected output bits give exact switch-free sums and memory updates.
Every source and target value is interior, so the frozen interior
fiber lemma supplies a legal raw lift of the complete selected path.
The construction has the bounds

    |s_j^*|<=2|j|+1,
    m/2-W-7/2 <= rho_j^* <= 7m/4+W+7/2  for j<=0.    (4)

For j>=0, a convenient additional bound derived below is

    3m/8 <= rho_j^* <= 5m/8.                          (5)

Let t be the compulsory signed-root phase in the first critical
half-arc, with sign epsilon in {-1,1}. The [critical-root cocycle](odd-pulse-critical-root-cocycle.md)
gives 7<=t<=P-4 and the actual formal memory s_t^0, satisfying
|s_t^0|<=2t-3. At an odd root t=2n+3 it also gives

    s_t^0=-4n+8*ell(floor(3*4^n/N))+3*epsilon.           (6)

Orient the reference to the positive root by complementing it if
epsilon=-1. Its oriented formal memory is S_j^0=epsilon*s_(t+j)^0.
Equation (6) implies

    S_0^0=3 modulo four.                              (7)

The proof uses (6) only for this congruence and the exact meaning of
the formal center; it does not estimate ell by a presumed distribution.

## 2. Alternating translations preserve the local column equations

For any integer delta divisible by four, define

    s_j=s_j^*+(-1)^j*delta,
    rho_j=rho_j^*+(-1)^j*delta/2,
    h_j=h_j^*.                                       (8)

These are oriented values. Their exact lift
2rho_j=2r_j+s_j+h_j*m follows immediately from the original lift.
The two scalar shifts cancel on each neighboring pair, so the selected
output is unchanged:

    rho_j+rho_(j+1)=rho_j^*+rho_(j+1)^*.

Similarly, the alternating memory translation preserves
s_(j+1)=-s_j+2*epsilon_j, where epsilon_j is the reference-dependent
coefficient of the switch-free memory recurrence. The height recurrence
and output bits are unchanged. If all translated normalized values
remain interior, every selected edge still has a legal raw lift by
the same interior-fiber lemma. Such a raw path has no exceptional
switch inside the window.

The translated path need not start at the critical seed, and this
argument does not assign legal columns before its left endpoint.
The following choice of delta makes it compatible with the actual
center without adding such an unsupported history.

## 3. Clip the translation to the available correction interval

Assume t-W>=4, and put

    K=floor((t-W-2)/3),
    lambda=(S_0^0+1)/4,
    q=max(-K,min(K,-lambda)),
    delta=4*(lambda+q).                               (9)

The integer lambda is well-defined by (7). This choice brings the
oriented root memory as close as the permitted correction interval
allows to the original value -1. In particular,

    s_0=-1+delta=S_0^0+4q,
    |delta|=max(0,|S_0^0+1|-4K).                     (10)

The translated local memory and the actual oriented formal memory
obey the same switch-free recurrence throughout this reference window.
Their difference therefore alternates, in both forward and backward
directions:

    s_j-S_j^0=4*(-1)^j*q.                             (11)

Since |q|<=K and floor((t+j-2)/3)>=K for every j>=-W, (11) proves
the exact centered bound at **all** window phases. Undoing the
orientation gives Z_(t+j)=epsilon*(-1)^j*q. Its sign alternates as
required by the zero-switch recurrence Z_(a+1)=-Z_a. This is a
consistent local correction annotation, not a construction of its
pre-window exceptional history.

## 4. An explicit translation bound and interior clearance

Using |S_0^0|<=2t-3 and the integer floor bound
K>=(t-W-4)/3 in (10) gives

    |delta|<= (2/3)t+(4/3)W+10/3.

The right-hand side is positive, so it also bounds the zero case in
(10). Now t<=P-4 and P=1110u imply

    |delta|<=740u+(4W+2)/3,
    E=|delta|/2<=370u+(2W+1)/3.                       (12)

Require the additional explicit inequality

    2223u>=80W+259.                                  (13)

The complete calculation relating it to the geometric clearance is

    m/4-W-9/2 - [370u+(2W+1)/3]
      =(6661u-9)/16-W-9/2-370u-(2W+1)/3
      =(2223u-80W-259)/48 >=0.                       (14)

Thus E<=m/4-W-9/2. For the backward half of the window, (4) now
gives

    rho_j >= m/4+1 > 1,
    rho_j <= 2m-1.

For completeness, (5) follows directly from the frozen forward
formula. At positive offset j let x_j=5*2^(j-1), so (3) gives
x_j<=m/8 and W+3/2<=m/8. For odd j the value is
m/2-x_j+j+3/2, which lies between 3m/8 and 5m/8. For even j>=2 it
is m/2+x_j-j-3/2; the inequalities x_j>=j+2 and x_j<=m/8 give the
same bounds. At j=0, (m+1)/2 also lies in that interval. Since
E<=m/4, the translated forward half lies in [m/8,7m/8], entirely
inside [1,2m-1] for the present m.

Every translated value is therefore interior. Section 2 supplies a
full legal raw path with the selected outputs, and Section 3 places
its memory in the true centered band at every phase.

## 5. Infinitely many qualifying members for every radius

Choose k in the exponent class (2), large enough to satisfy (3),
(13), and

    N>10*2^(4W+6)+3.                                 (15)

All three conditions hold eventually in that class because both N
and u tend to infinity with k. The frozen distance estimate states
that a signed root at distance h from either critical endpoint
would force N to divide a nonzero integer of absolute value at most
10*2^h+3. Equation (15) therefore gives

    t>4W+6, P-t>4W+6.

In particular t-W>=4, and the complete radius-W window is strictly
inside the usable critical half-arc through J=P-2. This also allows
us to retain the older, stronger-looking absolute memory estimate.
From (4), (8), and the first inequality in Section 4,

    |s_j|<=2W+1+|delta|
          <=(2/3)t+(10/3)W+13/3
          <=2(t-W)-3 <=2(t+j)-3.                    (16)

The penultimate inequality is equivalent to 4t>=16W+22, which follows
from t>4W+6. Thus the translated local witnesses satisfy every
condition in (1), not only the centered bound.

This proves the unbounded assertion without computing the enormous
phase t, the discrete logarithm locating it, or the integer in (6).
Those quantities determine the finite choices in (9); the inequalities
prove that the choices exist and are valid for each qualifying member.

## 6. A small actual reference window with zero correction

The first member k=1 is base 3327, with m=1663 and P=1110. Its
archived compulsory positive-root visit is t=661. Equation (6) has
n=329 and ell=164, giving the exact formal root memory

    s_661^0=-4*329+8*164+3=-1.

The radius-two frozen witness is already centered exactly: delta=q=0.
Its complete window covers phases 659 through 663, including two
preceding columns. By recurrence its memory equals s_a^0 at every
one of those five phases. All four columns lift legally. This is
stronger than merely lying somewhere inside the correction band.

The companion independently verifies this raw path and two further
paths on the same actual reference window with root corrections
q=-50 and q=50. Their root translations are -200 and 200, and their
scalar translations have magnitude 100. At every phase the correction
magnitude is at most the available bound, which is at least 219.
These are three selected complete local paths, not an exhaustive
frontier search. The companion reconstructs the root memory by exact
integer quotient digits and extends it only across the four local
columns; it performs no full reference or tail replay.

The frozen [pulse-memory control](odd-pulse-memory.md), Section 8,
already records that the genuine incoming-superset pulse in base 3327
is empty at relative phase 13. Hence none of these much later local
paths is reachable from that seed. In particular exact formal-memory
agreement, with Z=0 and a complete preceding local window, is not
sufficient to recover seed reachability. The cited phase-13 result
is used as an archived bounded observation and is not rerun here.

## 7. Failed shortcuts and remaining information

Keeping the original root memory fixed at -epsilon would require
|epsilon*s_t^0+1|<=4K. For odd t=2n+3 this is a condition on the
odd-digit count in (6), roughly excluding extreme parity bias in
a prefix of the expansion of 3/N. The universal bound |s_t^0|<=2t-3
does not imply it: its slope two exceeds the centered radius slope
four thirds. No uniform digit-balance theorem is assumed here.
Allowing the translation (9) avoids that unsupported step.

Conversely, translating directly to the exact center with q=0 would
permit |delta| as large as 2t-2. Its scalar shift can approach P,
far exceeding the uniform backward clearance m/4. Exact centering
alone does not prove local legality. Clipping within the available
correction band is what reduces the shift to (12).

The antipodal identity s_t^0+s_(t+P)^0=-4A at odd t also does not
justify choosing the more convenient signed root: precisely one
signed root lies in the relevant critical half-arc. The antipodal
root lies outside it, and the odd integer A need not be small. This
identity provides no missing bound used in the proof.

Finally, (11) controls an annotation, not the existence of preceding
exceptional events realizing q with the required carry bits. A
stronger reference-dependent bound on actual switches or a constraint
on their reachable histories can add information not satisfied by
this construction. This note addresses exactly the frozen linear
centered band in (1). It does not claim compatibility with every
possible future refinement, nor supply abstract-automaton or raw
reachability from the critical seed.

## 8. Reproduction and evidence boundary

```sh
python3 -B scripts/validate_odd_root_centered_compatibility.py
```

The new report `results/odd_root_centered_compatibility.json` binds the
baseline, this proof, the companion, and the frozen arithmetic and raw
column sources. It contains the complete three local raw witnesses,
their formal memories, correction annotations and outputs. The
companion checks the exact rational coefficients in (14), reconstructs
the small root quotient, and checks twelve raw columns with the frozen
independent sum/difference solver. No broad scan, old suite, or old
validator is rerun. The unbounded theorem is the written argument in
Sections 1-5; the small calculations are controls of its local mechanism.
