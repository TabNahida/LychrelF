# A lower cutoff from the robust antipodal extinction region

## Result and inherited setting

The four-interval theorem and the conductor refinement combine to give
the following stronger sufficient condition. In the qualifying
stationary-positive, two-critical, valuation-two setting, put

    b=2m+1, N=4m+9, L=ord_N(-2), P=L/2, J=P-2.

The complete incoming-superset first-site pulse is empty by J-1 if

    N>=2^44 and
    L>(200/3)*sqrt(N)*(1+ln N)+50/3.              (1)

In particular, the simpler conditions

    N>=2^44 and L>=N/1024                         (2)

suffice. Both root parities and all earlier boundary histories are
included. The inherited fixed-prefix reduction gives the third
normalized reset and excludes fourth avoiding chains under these same
hypotheses.

The [conductor refinement](odd-pulse-conductor-refinement.md), with its
[independent review](odd-pulse-conductor-refinement-review.md), supplies
the character and exceptional-gap estimates. The
[robust interval union](odd-pulse-robust-interval-union.md) supplies the
local extinction theorem and exact half-orbit counting. This note makes
their composition explicit and certifies the new cutoff by rational
arithmetic. It leaves all predecessor files unchanged.

These are sufficient conditions for a specified auxiliary pulse. They
do not settle all odd bases, unrestricted auxiliary termination, or
ordinary Lychrel existence. Extinction by J-1 does not establish that
an earlier local root window is unreachable.

## 1. The finite gap mass at K=51

The qualifying arithmetic gives L<N/3, m=3 modulo four, all prime
divisors of N at least thirteen, and gcd(N,15)=1. The exact local-order
restriction proved in the conductor refinement implies

    gcd(2^k-1,N)<=B_k,
    B_k=1                         if 4 does not divide k,
    B_k=(2^(2h)+1)/5               if k=4*2^a*h, h odd.

Define

    U_K=sum_(k=2)^K (28k+21)*B_k.

At K=51 the exact sum is

    U_51=1108095590.                              (3)

To expose the calculation, the baseline sum with every B_k replaced by
one is 14K^2+35K-49, equal to 38150 at K=51. Only these terms add
anything to that baseline:

| k | B_k | Excess (28k+21)(B_k-1) |
| --- | --- | --- |
| 12 | 13 | 4284 |
| 20 | 205 | 118524 |
| 24 | 13 | 8316 |
| 28 | 3277 | 2637180 |
| 36 | 52429 | 53948412 |
| 40 | 205 | 232764 |
| 44 | 838861 | 1051091580 |
| 48 | 13 | 16380 |

Their sum, plus 38150, gives (3). The companion records all fifty
terms, not just the nontrivial ones.

For every actual history on n=t-2 columns of the usable half-arc, the
frozen gap theorem permits ordinary contacts between exceptional
events and gives

    |Z_t|<=1+U_51+floor(n/52).

Since n<P<N/6,

    4|Z_t|<4+4U_51+N/78.                         (4)

This is an all-history bound; it does not replace the raw state graph
with a scalar existence quotient after a boundary contact.

## 2. A uniform memory budget from N>=2^44

The conductor estimate is

    |s_t^0|<=8sqrt(N)*(1+ln N)*(2+ln N)+3,
    s_t=s_t^0+4Z_t.                              (5)

Let N0=2^44. The finite exponential certificate

    sum_(j=0)^4 (7/10)^j/j!=482921/240000>2

gives ln2<7/10 and ln N0<154/5. Consequently

    8(1+ln N0)(2+ln N0)/sqrt(N0)
      <8*(159/5)*(164/5)/2^22
      =6519/3276800.                             (6)

The function A(x)=x^(-1/2)(1+ln x)(2+ln x) decreases for ln x>=8,
because its logarithmic derivative is

    -1/2+1/(1+ln x)+1/(2+ln x)<0.

The elementary inequality ln2>1/2 gives ln N0>22, so (6) holds
uniformly for all N>=N0. Combining (4)-(6) gives

    |s_t|<(6519/3276800+1/78)*N+7+4U_51.         (7)

The desired local budget is S=m/16=(N-9)/64. Subtracting the right
side of (7) from this budget leaves

    (104159/127795200)*N-283672471497/64.          (8)

Its coefficient is positive and its value at N0 is exactly

    618138337458553/62400>0.                      (9)

Therefore every actual history satisfies

    |s_t|<m/16                                   (10)

throughout the usable half-arc whenever N>=2^44. No lower bound on
L was used in this memory argument. It retains arbitrary earlier
exceptional switches through Z_t.

## 3. Unit density and the antipodal counting identity

Use S=m/16. The four fatal reference intervals have union F satisfying

    |F|>=(31N-855)/128,
    F=-F modulo N.

The local theorem applies because m>=55 implies m>=9S+24, and all
N>=2^44 easily satisfy this condition. Its even-phase congruence
s-2d=3 modulo four is inherited from the seed and survives all
exceptional switches. Thus (10) supplies both the memory bound and
the correct congruence to that theorem.

Let U_F count the unit residues of F. The reviewed conductor argument
also gives phi(N)>=2^omega(N)*sqrt(N). Inclusion-exclusion over the
four intervals therefore gives

    U_F/phi(N)>=delta(N),
    delta(N)=31/128-855/(128N)-4/sqrt(N).           (11)

At the new cutoff,

    delta(2^44)=545355619892393/2251799813685248,
    delta(2^44)-6/25
      =123091615198337/56294995342131200>0.         (12)

Both error terms in (11) decrease with N, so U_F/phi(N)>6/25
uniformly above the cutoff.

For K=<4>, |K|=P, the identity 4^(P/2)=-1 and F=-F imply that
exactly half the full-period visits occur in any P/2 consecutive
indices. With the conductor interval estimate

    B_I=2sqrt(N)*(1+ln N),

the robust-union theorem bounds the number of usable even-phase hits
from below by

    (L/4)*U_F/phi(N)-2B_I-1.                     (13)

The subtraction of one retains the endpoint audit: the last three
even phases excluded from the usable set can contain at most one hit.
At phases P and P-2 the reference is outside F. This is the exact
half-orbit argument; it has no time-prefix Fourier loss.

By (11), an even sharper sufficient length condition than (1) is

    L>[16sqrt(N)*(1+ln N)+4]/delta(N).            (14)

Using the convenient bound delta(N)>6/25 in (13) yields exactly
(1). A positive hit count supplies an even start t<=P-6. The local
three-column theorem empties every incoming history by
t+3<=P-3=J-1, proving the claimed extinction and its inherited
fixed-prefix consequences.

## 4. The simpler relative-length condition

The function H(x)=(1+ln x)/sqrt(x) is decreasing for ln x>1.
At N0=2^44 it is less than (159/5)/2^22. Under L>=N/1024,
the right side of (13) is strictly greater than

    [6/(25*4096)-4*(159/5)/2^22]*N-1
      =(741/26214400)*N-1.                       (15)

Its coefficient is positive; its value at N0 is

    12431917031/25>0.                            (16)

Monotonicity extends this lower bound to all N>=N0. This proves (2)
without evaluating a numerical logarithm or approximating an orbit.

## 5. Limits of direct constant tuning

The choice K=51 balances the linear long-gap correction against the
finite short-gap mass. More terms are not automatically better: k=52
has B_52=13421773 and increases U_52 to 20932054311. With the same
N0 and logarithm coefficient, the memory margin in (8) becomes

    -16570161877502207/254400<0

when K=52 replaces K=51. That failed bound is retained as a negative
control, not as a counterexample to extinction.

Likewise L>=N/2048 cannot be certified at N0 by simply reusing the
constant 6/25 in (15): its coefficient would be

    6/(25*8192)-4*(159/5)/2^22=-27/26214400<0.

This does not imply survival for such orbits. The sharper density
formula, better analytic constants, or additional dynamics would have
to be assessed separately. The present note makes no optimality claim
for either 2^44 or 1024.

## 6. Reproducible exact checks

```sh
python3 -B scripts/validate_odd_pulse_antipodal_cutoff.py
```

The companion independently enumerates the fifty terms of U_51,
checks the logarithm certificate, every rational margin above, the two
negative controls, predecessor report bindings, and the unchanged
frozen checkpoint hash. It uses integers and rational numbers only.
It does not rerun old raw-tail replays, arithmetic scans, or test suites.
The all-parameter proof is Sections 1-4; finite arithmetic controls
verify its constants and provenance rather than replace that proof.
