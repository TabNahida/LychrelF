# Exceptional-history bounds for the valuation-three tail

## 1. Result and scope

Let `b=2m+1` be stationary-positive, with `m=8t+1>=25`, so that
`v2(b+5)=3`. Orient the first critical site as A and number it as phase zero.
The exact length-one two-row reduction in the
[local theorem](odd-valuation-three-local-windows.md) leaves, at phase
two, the outer raw seed

    (a,d_outer,e,f,p)=(0,0,e,f,(m-1)/2-e+f), e,f in {0,1}.

The inner row can be deleted on the subsequent reference segment where
every reference normalized value satisfies `1<=r<=2m-1`. It emits the
two-symbol alphabet `C,C+m`. Every result below concerns actual outer
raw paths from this seed, and requires the whole segment from phase two
to the phase under discussion to remain in that interior domain. It
allows all earlier legal ordinary and exceptional boundary histories.

For the lifted memory `2rho=2r+s+h*m`, let `s_j^0` be the formal memory
obtained by setting every exceptional switch to zero. This supplement
proves

    s_j=s_j^0+4Z_j,
    |Z_j|<=kappa_j=floor((j-2)/3),
    |s_j|<=2j-3+4*kappa_j.                              (1)

In particular the normalized frontier has at most `24*(2*kappa_j+1)`
rows, and the raw frontier at most `48*(2*kappa_j+1)` rows. The changed
first-carry seed is checked explicitly; the earlier valuation-two
statement is not imported with its scope unchanged.

Put `N=4m+9` and `L=ord_N(-2)`. On a segment of `n=j-2<L` columns,
the stronger bound, for every integer `K>=1`, is

    |Z_j|<=min(kappa_j, floor(1+W_K+n/(K+1))),
    W_K=(14/3)*K^2+(58/3)*K-48+48/(K+1).                (2)

Optimizing `K` gives `|Z_j|=O(n^(2/3))` uniformly in the base. This
controls the exceptional-history correction, not the formal memory
itself. No fatal-window encounter or global tail extinction follows
from (1) or (2) alone.

There is a concrete reason to retain this limitation. The frozen
[base-3507 certificate](../results/odd_higher_valuation_entries_certificate.json.gz)
has an actual first entry at time four, with source width 1393, one
critical site, and valuation three. Its word chain is

    W4 -> W3 -> W2 -> P1 -> S.

Thus complete triple predecessors of `P1` exist. Universal claims
`Pre^2(P1)=empty` and `Pre^3(P1)=empty` are false in this scope.
The present result is a conditional tool for more selective arithmetic
or higher-row arguments. It is not an ordinary Lychrel construction.

## 2. Lifted memory and the changed initial prefix

Write the reference first carries as `(c,d)`, and its next high carry
as `D`. Exact inner-row deletion gives

    C-(r+r')=m*K+epsilon,
    K=1-3d, epsilon=1-2d                  at even phases,
    K=d-1, epsilon=c+D-1                  at odd phases.

For an actual outer row, put `rho=p+e-f`, let `E` be its next second
low carry, and set `z=E-f`. The raw identity is

    rho+rho'=C+beta*m+(2m+2)z, beta in {0,1}.

Starting from `s_2=1,h_2=-3`, it gives the exact annotations

    s'=-s+2epsilon+4z,
    h'=2K+2beta-h+4z.                                    (3)

The integers `s,h` stay odd. Since `|epsilon|<=1`, the formal recurrence
has `|s_j^0|<=2j-3`. Iterating (3) defines

    Z_j=sum_(q=2)^(j-1) (-1)^(j-1-q) z_q,
    s_j=s_j^0+4Z_j.                                      (4)

The new seed has first carries `00`, so the first two columns need
their own audit. The reference values at phases 2,3,4 are
`2m-1,4,2m-10`. The emitted alphabets are respectively

    phase 2: {2,m+2},
    phase 3: {m-5,2m-5}.

Complete raw inversion over `m=8t+1,t>=3` gives the following normalized
layers, written `(a,d_outer,e,rho)`:

| Phase | Normalized rows, with `e=0,1` | Raw rows |
| --- | --- | ---: |
| 2 | `(0,0,e,(m-1)/2)` | 4 |
| 3 | `(0,1,e,(m+5)/2)` | 4 |
| 4 | `(1,0,e,(3m-15)/2)`, `(1,1,e,(m-15)/2)` | 8 |

Every row has the full domain `t>=3`. All these normalized values are
strictly between zero and `2m`. Every legal edge in both columns has
`z=0`, so `Z_2=Z_3=Z_4=0`. The companion reconstructs the complete
affine raw layers with the independent sum/difference inversion, not
the direct-input inversion used during discovery.

## 3. Output omission and the signed-switch potential

The exact inner-row formula is

    C=(r'-a_inner-D_inner)/2+b*d_inner.

The first term is an integer in `[0,m-1]`: its numerator lies between
`-1` and `2m-1`, and integrality removes both odd extreme values.
Consequently

    C in [0,m-1] union [2m+1,3m].

Neither `C` nor `C+m` equals `2m`. The raw switch law also implies that
`z=1` enters `rho'=b`, while `z=-1` enters `rho'=-1`. An exceptional
source followed by another nonzero switch would require one of

| Source | Target | Switch | Required output |
| ---: | ---: | ---: | ---: |
| `b` | `b` | `1` | `2m` |
| `-1` | `-1` | `-1` | `2m` |
| `-1` | `b` | `1` | `-2` |
| `b` | `-1` | `-1` | `4m+2` |

All are impossible. Thus successive nonzero switches are at least two
columns apart. This is not a three-column spacing theorem.

Retain the second low carry `e`. Write `N` for ordinary normalized
values `0,...,2m`, `P` for `rho=b`, and `M` for `rho=-1`. The necessary
carry automaton has exactly these possible transition types:

    N,e -> N,E, z=0, either E,
    N,1 -> P,1, z=1,
    N,0 -> M,0, z=-1,
    P,1 -> N,0, z=0,
    M,0 -> N,1, z=0.                                    (5)

For a positive switch raw legality forces source `e=1`; for a negative
switch it forces `e=0`. The exceptional fibers are respectively
`(e,f,p)=(1,0,2m)` and `(0,1,0)`. The next zero switch forces the
displayed successor `e`. Ordinary boundary restrictions can remove
edges from (5), and cannot add any.

Start at phase four, ordinary with `Z=0`. For `n=j-4`, put
`A_n=(-1)^n Z_(n+4)` and `p=n mod 2`. An edge changes `A` by
`Delta=(-1)^(p+1)z`. Use the potential

| `p` | `N,e=0` | `N,e=1` | `P,e=1` | `M,e=0` |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 1 | 2 | -3 |
| 1 | 1 | 0 | -3 | 2 |

Each of its 16 parity-labelled edges satisfies

    3*Delta-1 <= V(target)-V(source).

Summation gives `3A_n-n<=2`, since the initial potential is zero or one
and the largest terminal potential is two. Complementing `e` and
exchanging `P,M` reverses every switch and gives `-3A_n-n<=2`.
Integrality proves (1), including the separately checked phases 2,3,4.

The correction belongs to the `2*kappa_j+1` integer interval
`[-kappa_j,kappa_j]`. For each memory value, changing odd height `h`
by two changes `rho` by `m`. The interval `[-1,2m+1]` therefore has at
most three values per memory. There are eight first-carry/low-carry
choices per normalized value and at most two raw fibers per normalized
row, proving the frontier bounds.

The tempting alternative argument that exceptional events themselves
have spacing at least three is invalid: the relaxed automaton allows
`P,1 -> N,0 -> M,0`, and its complement. Events can have gap two;
their signed contributions may cancel. Equation (1) bounds a signed
sum, not an event count. No liftability claim is made for arbitrary
paths of the relaxed automaton.

## 4. Unit coordinates and order equality at valuation three

The ordinary reference coordinate satisfies

    w'= -2w modulo N,
    2w=2r+c+2d+3 modulo N, N=4m+9.

The root `A(k=1)` has coordinate `5/2`; critical A and D have
coordinates `-3/4` and `3/4`. A stationary-positive critical orbit
therefore equates `5/2` to a unit multiple of `3/4`. Multiplication by
a unit preserves gcd with `N`, so `gcd(5,N)=gcd(3,N)`. These gcds
divide coprime integers, hence both are one. In particular all actual
reference coordinates are units and the reference period is
`L=ord_N(-2)`.

Here `N=32t+13`. The Jacobi supplementary laws give

    (2/N)=(-1)^((N^2-1)/8)=-1,
    (-1/N)=1, hence (-2/N)=-1.

Let `r=ord_N(2)` and `ell=ord_N(-2)`. Applying the Jacobi character
to the respective order equations forces both `r` and `ell` to be
even. Thus `(-2)^r=1` and `2^ell=1`, which imply `ell|r` and `r|ell`.
Consequently

    ord_N(2)=ord_N(-2)=L.                               (6)

This argument works for composite `N` and needs no prime-support,
antipodality, conductor, or number-of-critical-sites hypothesis.

## 5. Centered gap identity, with ordinary contacts allowed

The exact smaller-output formulas are

    C=3m+1-md-r-c-D                 at even phases,
    C=m-1-r+(3m+2)d                 at odd phases.

Set `q_j=4rho_j+9 modulo N`. Substitution into the raw law, using
`4m=-9 modulo N`, gives

    q_(j+1)=-q_j-4w_j+delta_j-10z_j modulo N,
    delta_even=1-2c+13d-4D-9beta,
    delta_odd=11+2c-15d-9beta.                           (7)

Enumerating the Boolean coefficients gives `|delta_even|<=14` and
`|delta_odd|<=13`. This bound deliberately includes unrealizable carry
choices and is therefore safe for every raw path. At exceptional
values, the small representatives are `q(-1)=5` and `q(b)=-5`.

Consider consecutive exceptional target visits at phases `a,a+k`.
By Section 3, `k>=2`. Ordinary boundary contacts inside the gap are
allowed. There is no intervening exceptional value, so every switch
except the last is zero. Put

    H=sum_(v=0)^(k-1) (-1)^(k-1-v) delta_(a+v).

Iterating (7) and summing the reference geometric progression gives

    q_(a+k)=(-1)^k q_a
            +4*(-1)^k*(2^k-1)w_a+H-10z_(a+k-1).

Since the final representative satisfies `q_(a+k)=-5z_(a+k-1)`,
this rearranges to

    4(2^k-1)w_a=A modulo N,
    A=-(-1)^k q_(a+k)-q_a-(-1)^k H,
    |A|<=14k+10.                                       (8)

The derivation uses the raw history through ordinary contacts. It does
not replace the carry frontier by a scalar existence relation.

## 6. Unit cancellation and a weighted length budget

Suppose `n<L`. Every actual gap satisfies `k<L`, so
`d_k=gcd(2^k-1,N)<N` by (6). Since `w_a` and four are units, the
right-hand side `A` in (8) cannot be zero as an integer: that would
force `N|(2^k-1)`.

A solvable (8) requires `d_k|A`. There are at most
`2*floor((14k+10)/d_k)` nonzero integers satisfying these bounds.
For each, the linear congruence has exactly `d_k` residue solutions.
Therefore at most

    2*d_k*floor((14k+10)/d_k) <= C_k=28k+20             (9)

coordinates can start a gap of length `k`. The reference coordinates
do not repeat on the segment, so (9) also bounds starting phases.
Counting all small integers before multiplying by the gcd would lose
this cancellation. Excluding zero without `k<L` would be invalid.

Let `E` count exceptional target visits and `e_k` count their consecutive
gaps of length `k`. If `E>=1`, then

    E-1=sum e_k, sum k*e_k<=n, e_k<=C_k.

For every integer `K>=1`, charge each gap its length divided by `K+1`.
A longer gap already pays at least one; for shorter gaps keep the
remaining positive weight. This proves

    E-1<=n/(K+1)+sum_(k=2)^K (1-k/(K+1))*e_k
        <=n/(K+1)+W_K.                                (10)

The exact sums are

    V_K=sum_(k=2)^K C_k=14K^2+34K-48,
    T_K=sum_(k=2)^K k*C_k=(28/3)K^3+24K^2+(44/3)K-48,
    W_K=V_K-T_K/(K+1)
       =(14/3)K^2+(58/3)K-48+48/(K+1).

If `K` exceeds the actual possible gap range, extending the displayed
nonnegative capacity sum only weakens the bound. If `E=0`, the bound
is immediate. Since `|Z_j|<=E`, (10) and (1) give (2).
Taking `K` near `(3n/28)^(1/3)` gives explicitly

    E<=14*(3n/28)^(2/3)+O(n^(1/3)).                    (11)

These constants are uniform over the stated valuation-three segments.
They give no sublinear bound for `s_j^0` and do not prove that a useful
four-column window is reached before the segment ends.

## 7. Reproduction and retained failed shortcuts

Run

```sh
python3 -B scripts/validate_odd_valuation_three_exceptional_memory.py
```

The [report](../results/odd_valuation_three_exceptional_memory.json)
archives the complete two-column affine prefix, all potential
inequalities, exact modular-recurrence identities, polynomial sum
identities, and selected unit-congruence controls. The frozen 2269
direct non-overview bindings are checked before and after validation.
The base-3507 certificate and its independent report are read and bound;
their historical whole-root computations are not rerun.

The unbounded claims are established by the derivations above together
with the exact affine prefix, not by selected modulus samples. A
separate review is recorded separately when available. The important
failed shortcuts retained here are: importing the old first-carry seed
without rechecking it; treating the signed potential as three-column
event spacing; dropping the complete-period zero right-hand side;
using correction control as formal-memory control; and claiming
universal double or triple `P1` extinction despite the frozen witness.
