# A usable first-site encounter for two-critical valuation-three references

## 1. Explicit sufficient conditions

Let `b=2m+1` be stationary-positive, with exactly two critical sites
`i1<i2` in its primitive L-pair stationary word, and `v2(b+5)=3`.
Put `N=4m+9=13 mod 32` and `L=ord_N(-2)`. Orient the first
critical site as A by complementing the reference when necessary.

This note proves that

    N>=2^36 and L>772*sqrt(N)*(1+ln N)                   (1)

imply

    Pre^2(P_(1,ell2))=empty, for every ell2 in {0,1,2,3}. (2)

These are complete necessary two-row prefix relations, with unrestricted
terminal carries. They become empty before any output modified by the
second selected interval is processed. A convenient simpler hypothesis is

    N>=2^38 and L>=N/16.                                (3)

The frozen first-site results already give `Pre^2(P_(2,ell2))=empty`
and `Pre^3(P_(3,ell2))=empty`. This supplement supplies a sufficient
condition for the remaining first-site length-one branch. It does not
assert a second-site reset, a complete entry-time bound, finite-center
closure, or ordinary Lychrel existence.

The full-frequency prefix method requested for this route also works.
By itself it gives the weaker sufficient condition

    N>=2^36,
    L>1544*sqrt(N)*(1+ln N)*(2+ln N)+16.                 (4)

The improvement from (4) to (1) uses exact antipodal folding of a
complete reference orbit and a fresh audit of the four late phases.
It does not discard time frequencies without justification.

As an explicit infinite application, (2) holds for

    N=6661^k, k>=1, k=7 mod 8,
    b=(N-7)/2, L=2220*6661^(k-1).                       (5)

The proof uses the frozen all-exponent arithmetic of this family;
it does not construct its enormous root words.

## 2. First-site reset, the actual root return, and the usable arc

Let `g=-2`. The opposite critical coordinates are `-3/4` and `3/4`.
Critical root membership forces `gcd(N,15)=1`, as proved in the
[exceptional-memory theorem](odd-valuation-three-exceptional-memory.md).
Thus `-1 in <g>` and the distance between the sites is

    P=L/2, i2=i1+P.

The Jacobi symbol `(g/N)=-1`, while `(-1/N)=1`. Applying it to
`g^P=-1` shows P is even. Consequently

    ord_N(4)=P, 4^(P/2)=-1 modulo N.                    (6)

Both sites lie strictly inside the root word: the root coordinate
`5/2` cannot equal either critical coordinate for `N>=109`.
Since `0<i1<i2<L`, one has `i1<P`. The next actual exterior root
is therefore at relative phase

    T=L-i1>P.                                          (7)

A visit to the root's complementary coordinate inside this half-arc
is a local reference landmark, not the end of the stationary word.
Confusing that landmark with the actual exterior root would truncate
the usable arc incorrectly. Complementing the orientation changes
coordinate signs but not the absolute word boundaries in (7).

The frozen [local theorem](odd-valuation-three-local-windows.md)
establishes the first-site reset superset at relative phase -3.
Before it, no critical site has occurred; the changed-mode landmark
does not coincide with that reset boundary. Thus every complete
two-row predecessor reaches phase two inside the exact raw seed

    inner normalized row: (0,0,1,2m-1),
    outer raw row: (0,0,e,f,(m-1)/2-e+f), e,f in {0,1}.

The local product determining this seed is unaffected by the second
interval, whose earliest modified column is P-3. The frozen spacing
bound P>=8 already suffices for this initial assertion.

The only ordinary reference states with normalized value zero or 2m
are A0 and D(2m). Their unique predecessors are the corresponding
critical sites. The endpoint after the first critical site is phase
one; the next endpoint is phase P+1. Thus every reference boundary
from phase two through P is strictly interior. No root return cuts
this segment short, by (7). The exact inner-row deletion is valid
throughout the part of this arc that precedes the second modification.

For an arbitrary second interval of length at most three, the first
possibly changed output is column P-3. We will use only even starts

    j=2,4,...,P-8.                                     (8)

Four columns beginning there end by boundary `j+4<=P-4`, strictly
before column P-3 is processed. The number of candidate starts is
`M=P/2-4=L/4-4`. The sufficient length conditions ensure M is positive.

## 3. The exact C interval and its unit density

The [reviewed formal-memory theorem](odd-valuation-three-formal-memory-completion-review.md)
controls every legal earlier boundary history on the usable arc:

    |s_j|<S, S=(N-105)/36, when N>=2^36.

Its nonrepetition hypothesis holds because `j-2<P<L`. The raw
annotation has odd s and h, and no assumption that exceptional
switches have been absent is made.

The [parity-free four-column lemma](odd-valuation-three-memory-window.md)
requires `m>=9S+24`, which is equality for this S. Its C-coordinate
band is

    22N+8S+122 <= 128w <= 23N-4S+1.

After substitution, define the integer interval

    I=[ceil((25N+111)/144), floor((103N+57)/576)].        (9)

Every coordinate in I lies in the ordinary C range `3<=w<=m+1`.
The upper clearance is `(41N-777)/576`, and the lower endpoint
is at least three for N>=13. The local lemma applies at any even
start in I. Its digit-complemented version applies in `-I mod N`.
Complementation negates s and h and preserves the all-history budget.

Let ell count the integers of I, and let U count the units among them.
The real width is `N/192-43/64`, so rounding gives

    ell >= (N-321)/192.

Inclusion-exclusion over the distinct prime factors gives
`U>=ell*phi(N)/N-2^omega(N)`. Every prime divisor is at least seven.
For each such prime power,

    phi(p^a)>=2*p^(a/2),

because `(p-1)^2>4p` at p>=7, and larger a only strengthens it.
Multiplication yields `phi(N)>=2^omega(N)*sqrt(N)`. Hence

    U/phi(N) >= eta(N):=1/192-321/(192N)-1/sqrt(N)
               > 1/193, for N>=2^36.                  (10)

The final comparison is exact at `2^36`, and both subtracted errors
decrease with N. The companion records the rational positive margin.

## 4. Full-frequency prefix discrepancy

The reviewed memory proof established, without an antipodal premise,

    |sum_(a=1)^H chi(a)|<=sqrt(N)*(1+ln N)

for every nonprincipal character modulo N. It retains the conductor
during inclusion-exclusion, using that every missing prime exceeds
four. Taking a difference of prefixes bounds an interval character sum
by `B=2sqrt(N)(1+ln N)`.

Let `K=<4>` have order P and index d in the full unit group G.
Average the d extensions of a character eta on K. If eta is trivial,
the principal character of G occurs exactly once and contributes
`U/d=P*U/phi(N)`; if eta is nontrivial, it does not occur. Every
remaining interval character sum is bounded by B. Therefore

    |sum_(h in K) 1_I(c*h)eta(h)
       -1_(eta trivial)*P*U/phi(N)|<=B.                (11)

The factor `1/d` is essential. The principal interval contribution
does not vanish as the parity-weighted principal sum did in the
formal-memory proof.

A time interval of length M on `Z/PZ` has normalized Fourier
coefficient sum at most `2+ln P`, including its zero coefficient.
Applying (11), whose zero-frequency main term is multiplied by M/P,
gives

    |#{0<=v<M: c*4^v mod N in I}-M*U/phi(N)|
      <=2sqrt(N)(1+ln N)(2+ln P)
      <=D(N):=2sqrt(N)(1+ln N)(2+ln N).                (12)

This counts a particular prefix in a particular unit coset, not an
average over starting coordinates. It retains all time frequencies.

At the candidate phases (8), `w_j=-3*4^v`, with `0<=v<M`.
By (10) and (12), their number of I visits is greater than
`M/193-D(N)`. Positivity follows from (4). Thus (4) already forces
a usable four-column extinction, with all incoming histories covered.

## 5. A stronger complete-coset count and the late-phase audit

The trivial-character case of (11) gives the complete-coset count F:

    F=#{h in K: -3h in I} >= P*U/phi(N)-B.             (13)

Equation (6) makes the coset antipodal. Put `J=I union (-I mod N)`.
These two intervals are disjoint. The complete J count is exactly
2F, and its indicator has time period P/2. Consequently the even
phases `2,4,...,P` contain exactly F visits to J.

Four of these even phases are too late for an arbitrary second
interval: `P-6,P-4,P-2,P`. None is in J. Here is a new exact audit
using `N=13 mod 32`; the old valuation-two terminal residues differ.

At phase `P-2h`, for h=0,1,2,3,

    w=3/4^(h+1) modulo N.

Writing each normalized coordinate as `(A+e/N)/256` gives:

| h | Possible A | e |
| ---: | --- | ---: |
| 0 | 64 | 192 |
| 1 | 16 | 48 |
| 2 | 68,196 | 12 |
| 3 | 17,49,81,113,145,177,209,241 | 3 |

For instance at h=3, the numerator a satisfies
`a=-3*N^(-1) mod 256`, hence `a=17 mod 32`. The companion checks
all eight N classes modulo 256. Since `N>192`, every listed point
lies strictly between `A/256` and `(A+1)/256`.

On the other hand, (9) gives, for N>=114,

    I/N subset [44,46]/256,
    J/N subset [44,46]/256 union [210,212]/256.         (14)

The lower margin uses `25/144-11/64=1/576>0`; the upper
margin is `(N-114)/(1152N)>=0`. Every open unit cell in the
table is disjoint from the closed intervals in (14). In particular
the closest coefficient 209 stays strictly below 210. Thus all
four late phases miss J, including their exact finite-N corrections.

Every visit counted by F therefore occurs at a start in (8). By
(10) and (13), condition (1) gives

    F>P/193-2sqrt(N)(1+ln N)>0.

The integer count is at least one. There the parity-free four-column
lemma kills every seed history by boundary P-4 at the latest.
No later second-site output or terminal carry can restore a path
whose prefix has already become empty. This proves (2).

The complete-count improvement is specific to the proved two-critical
symmetry and the terminal audit. For a general single-critical orbit,
an arbitrary full-period encounter cannot be folded into its shorter
usable tail.

## 6. A simple cutoff and an infinite family

The function `(1+ln x)/sqrt(x)` decreases for `ln x>1`.
At `N0=2^38`, use the certified bound `ln2<7/10` to obtain

    772*(1+ln N0)/sqrt(N0)
      <772*(138/5)/2^19=13317/327680 <1/16.

The final difference is `7163/327680>0`. Monotonicity proves (1)
whenever (3) holds; the memory cutoff `2^36` is also satisfied.

The [6661 arithmetic certificate](odd-pulse-root-window.md), Section 5,
proves for every k>=1 that N=6661^k is stationary-positive with
exactly two critical sites and period `2220*6661^(k-1)`.
It uses the nonzero prime-power order lift, membership of 3/5 in
the generated subgroup, and exclusion of 5 from the signed powers.
These arithmetic claims are independent of the later valuation-two
local-window application in that older document.

Since `6661=5 mod 32`, its power is 13 modulo 32 exactly when
`k=7 mod 8`. These positive exponents start at seven. Thus
`N>2^84>2^38`, using `6661>2^12`, and
`L/N=2220/6661>1/16`. This proves the infinite application (5)
without enumerating any full lifted orbit or predecessor product.

## 7. Evidence boundary and failed transfers

Run the new exact companion:

```sh
python3 -B scripts/validate_odd_valuation_three_two_critical_encounter.py
```

The report records the derived band endpoints, density and cutoff
margins, every terminal residue class, phase-count algebra, and the
small modular selection for (5). The nonprincipal-character estimate,
normalized subgroup average, first-site reset, and four-column raw
exclusion are frozen reviewed dependencies. Their scopes are explicitly
rechecked above. No old producer, full root orbit, inverse product,
or broad base census is rerun.

The preserved predecessor is
`results/valuation_three_uniform_checkpoint_verification.json`,
SHA256 `29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee`.
All 2300 frozen direct bindings are checked before and after validation.
Any separate mathematical review is archived separately.

The failed shortcuts are material: a signed-root landmark is not the
actual exterior return; the second interval can alter column P-3;
starts at P-6 are therefore unsafe for an unrestricted second length;
the old terminal residue list uses a different modulus class; the
principal interval character cannot be dropped; and a first-site
two-row exclusion is not a proof of a later reset or an all-width
entry theorem.

