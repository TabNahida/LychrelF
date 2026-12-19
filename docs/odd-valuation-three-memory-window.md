# A lifted memory and a parity-free four-column window

## 1. Exact one-row tail and a new scope

The [valuation-three local theorem](odd-valuation-three-local-windows.md)
leaves a length-one double-predecessor tail at relative phase two.
In critical-A orientation, its inner normalized row is (0,0,1,2m-1)
and its outer raw seed is

    (0,0,e,f,(m-1)/2-e+f), e,f in {0,1}.

Here m=8t+1>=25 and b=2m+1. Deleting the inner row is exact on
each subsequent interior reference segment: every reference normalized
value r must satisfy 1<=r<=2m-1. The first carries of the retained
inner row alternate between (c,1-d) and (1-c,d) at even and odd
relative phases. It independently emits one of C or C+m, where

    C-(r+r')=m*K+epsilon,
    K=1-3d, epsilon=1-2d                       at even phases,
    K=d-1, epsilon=c+D-1                       at odd phases.

These follow from the same inner-row equations as in the frozen
[lifted-memory proof](odd-pulse-lifted-memory.md). They use neither
the outer first carries nor m=3 modulo four. The changed outer seed
therefore requires rechecking the consequences, rather than importing
the older theorem's entire scope.

For every actual outer path define rho=p+e-f and annotate it by odd
integers s,h through

    2rho=2r+s+h*m, s_2=1, h_2=-3.

The raw identity rho+rho'=C+beta*m+(2m+2)z, with beta in {0,1}
and second-carry switch z=E-f in {-1,0,1}, gives exactly

    s'=-s+2epsilon+4z,
    h'=2K+2beta-h+4z.

Thus every earlier boundary history is allowed and

    |s_j|<=6j-11, j>=2.

If all earlier switches vanish, the stronger bound is |s_j|<=2j-3.
At even phases the corrected memory s_j-2d_j stays -1 modulo four,
because its two-column increment is

    8d_j-4+4(z_(j+1)-z_j).

This is a new derivation for the changed seed. It does not claim the
older sharper all-history occupancy bound F(j) without checking its
additional hypotheses.

## 2. A sufficient window without the old modulo-four assumption

Let m>=25 be odd, let S>=1 be a real incoming memory budget, and
suppose m>=9S+24. At an even relative phase in reference class A or
C, write its first carries as (c,0), c in {0,1}. Assume every incoming
outer history has the odd-height annotation above with |s|<=S. If

    (11m+S+8)/16 <= r <= (23m-S-12)/32,              (1)

then every such history is extinct after four columns. For reference
class D or B use the reflected value 2m-r and the complemented history.
No congruence between m and s modulo four is needed.

The statement is local. The reference must belong to the interior
segment where the one-row reduction applies. Existence of a usable
visit to (1) is a separate arithmetic problem. The interval can contain
no integer at small parameters; this makes the sufficient test empty,
not false.

## 3. Complete proof of the four-column exclusion

The reference states after the starting A or C state are A,A,A, with

    r1=2m-2r-c, r2=4r+2c-2m, r3=6m-8r-4c.

The bounds (1) and m>=9S+24 put r1,r2 strictly between m/2 and m,
and r3 strictly between zero and m/2. Thus the four smaller outputs are

    C0=3m+1-r-c, C1=m-1-r1,
    C2=3m+1-r2, C3=m-1-r3.

The only legal incoming odd heights are h=-1 or h=1. For h>=3,
rho>2m+1; for h<=-3, rho<-1. Both remaining source normalized
values are strictly interior. Put

    alpha=(5m+2-4r-2c-s)/2,
    beta=(8r-5m+4c+s-4)/2,
    gamma=(15m+6-16r-8c-s)/2.

The first possible differences output-rho are alpha,alpha+m,alpha+2m.
Their exact bounds give

    (17m-7S+12)/16 <= alpha <= (9m+3S)/8,
    m+2 <= alpha <= 2m-1.

Only alpha is legal. No exceptional endpoint exchange occurs. The
next differences are beta-m or beta, with

    (m-S)/4 <= beta <= (3m+3S-12)/8,
    1 <= beta <= m-2.

Only beta is legal, again strictly interior. The third differences are
gamma or gamma+m. The new lower endpoint in (1) gives

    (7m-S+8)/4 <= gamma <= 2m-1,
    m+2 <= gamma.

Thus only gamma is legal, and in particular gamma cannot be the
exceptional difference 2m+1. This is the step that previously used
m=s=3 modulo four. The upper endpoint in (1) then gives

    C3+m-gamma=(32r+16c+s-23m-8)/2<=-2.

Both possible fourth differences are below -1, so no raw fourth edge
exists. The argument allows every first-carry choice of the outer row;
it proves emptiness of a necessary normalized superset. The exact
raw endpoint-exchange law is retained throughout.

The old larger interval allowed gamma=2m+1 when the modulo-four
classes differed. Its exchange to -1 can preserve a path, so merely
copying that interval is invalid. Here the stronger lower bound on r
keeps gamma strictly interior. The cost is a narrower sufficient region.

## 4. Modular bands and a direct all-history test

Let N=4m+9. The C coordinate is w=r+2 and the A coordinate is
w=r+2m+6. Multiplying (1) through gives exact integer tests

    C: 22N+8S+122 <= 128w <= 23N-4S+1,
    A: 86N+8S+58  <= 128w <= 87N-4S-63,

plus their antipodal intervals modulo N. The total number of integer
coordinates in the four disjoint components is at least

    (N-12S-249)/32.

Indeed the radial real width is (m-3S-28)/32, each closed component
contains at least its real width minus one integer, and there are four
components. A negative lower bound is harmless.

At even relative phase j the actual reference coordinate is

    w_j=-3*4^((j-2)/2) modulo N.

Taking S=6j-11 supplies a direct sufficient test valid after arbitrary
earlier legal boundary histories. The size premise becomes

    N>=216j-291.

The four columns must still end before any second-site modification
or before the usable interior reference segment ends. These tests do
not prove inevitable encounter, full-root reachability, a third-row
reset, or an all-base growth bound.

## 5. Exact controls and review status

The [companion](../scripts/validate_odd_valuation_three_memory_window.py)
checks every affine inequality in Section 3 over the
unbounded real parameter domain by endpoint substitution. After setting
S=1+u and m=9S+24+v, all required lower margins have nonnegative
coefficients in u,v and the asserted strict margins have positive
constant terms. The raw controls independently invert selected windows
from all legal carry rows with the permitted incoming heights. They
support the implementation; the written inequalities prove the
unbounded local claim.

The saved [report](../results/odd_valuation_three_memory_window_validation.json)
contains 208 exact endpoint margins for 26 inequalities and 456 selected
complete raw windows, totaling 1824 raw columns. Reproduce it with

```sh
python3 -B scripts/validate_odd_valuation_three_memory_window.py
```

This authored supplement awaits separate mathematical review when first
created. A completed review, if obtained, is recorded separately rather
than inferred from the control script. No inherited file is changed.
