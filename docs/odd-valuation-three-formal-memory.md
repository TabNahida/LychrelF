# Formal and total memory bounds without antipodal symmetry

## 1. Results and their boundary

Let `b=2m+1` be stationary-positive with a critical site and
`v2(b+5)=3`. Thus `m=8t+1>=25` and `N=4m+9=13 mod 32`.
Orient the first critical site as A and start the exact length-one
double-predecessor tail at relative phase two. Every actual-history
statement requires the whole segment from phase two to remain in
`1<=r<=2m-1`, where the [one-row deletion](odd-valuation-three-local-windows.md)
is exact. Let `L=ord_N(-2)` and consider phases with `n=j-2<L`.

Write `s_j=s_j^0+4Z_j`, where formal memory sets every exceptional
switch to zero. This note proves

    |s_j^0| <= B(N):=8*sqrt(N)*(1+ln N)*(2+ln N)+3.       (1)

No two-critical, antipodality, or even-root assumption is needed.
Combining (1) with the frozen
[exceptional theorem](odd-valuation-three-exceptional-memory.md) gives,
for every integer `K>=1`,

    |s_j| <= B(N)+4*min(floor(n/3),
                        floor(1+W_K+n/(K+1))),
    W_K=(14/3)K^2+(58/3)K-48+48/(K+1).                  (2)

A convenient explicit uniform consequence is

    N>=2^36  =>  |s_j| < (N-105)/36.                    (3)

This covers every earlier legal boundary history on the stated segment.
It does not prove a usable extinction-window encounter. The base-3507
complete triple predecessor remains a counterexample to universal
double or triple P1 extinction. No ordinary Lychrel construction follows.

The family `N_k=7021*2401^k` has an additional exact property: its
full formal-memory cycle has zero drift despite lacking antipodality.
Section 7 proves this with a finite exact base lemma and uniform lifting.

## 2. The reference cocycle survives the change of valuation

The exact formal recurrence on the interior segment is

    s_(j+1)^0=-s_j^0+2epsilon_j, s_2^0=1,
    epsilon_j=1-2d_j                       at even j,
    epsilon_j=c_j+d_(j+1)-1                at odd j.

Since `c_(j+1)=d_j`, the corrected even memory `u_j=s_j^0-2d_j` obeys

    u_2=-1, u_(j+2)-u_j=4*(2d_j-1).                    (4)

The uncorrected two-column increment has the additional term
`2(d_(j+2)-d_j)`; omitting it would be wrong.

The canonical coordinate evolves by `w'=-2w mod N`. Its ordinary
class intervals give the following exact high-carry decoder:

| Class | Coordinate range | d | floor(4w/N) |
| --- | --- | ---: | ---: |
| C | `3<=w<=m+1` | 0 | 0 |
| D | `m+3<=w<=2m+3` | 1 | 1 |
| A | `2m+6<=w<=3m+6` | 0 | 2 |
| B | `3m+8<=w<=4m+6` | 1 | 3 |

The margins below the next quarter boundary, after multiplication by
four, are respectively `5,6,3,12`. This uses `N=4m+9`, not a
valuation-two congruence. Hence `d_j=floor(4w_j/N) mod 2`.

For canonical residues define `f_N(x)=2*(x mod 2)-1`. Since N is odd,
`w_(j+2)=4w_j-a_j*N` implies `a_j mod 2=w_(j+2) mod 2`.
The initial coordinate `w_2=N-3` therefore gives

    u_(2q+2)=-1+4*sum_(v=1)^q f_N(-3*4^v mod N).        (5)

At even phases, adding `2d` leaves a constant of magnitude one.
The next odd phase adds at most two. Thus a parity-prefix bound,
multiplied by four and increased by three, controls every formal memory.
Extending this reference cocycle through a later critical site does
not extend the physical one-row deletion.

## 3. Units and the time period

The root `5/2` and critical coordinate `-3/4` share a multiplicative
orbit. Their gcds with N are equal and divide 5 and 3 respectively.
Thus `gcd(N,15)=1`, so all prime divisors of N are at least seven.

The [reviewed order argument](odd-valuation-three-exceptional-memory-review.md)
uses `(2/N)=(-2/N)=-1` to make both orders even; they then divide
each other. Consequently

    ord_N(2)=ord_N(-2)=L, ord_N(4)=P=L/2.

The number of base-four steps in (5) is less than P when `n<L`.
One-period Fourier completion suffices. Also `L<=phi(N)<N`.
No lower bound on L or distribution hypothesis is used.

## 4. Character completion with every time frequency retained

This section checks the scope change from the reviewed
[character proof](odd-pulse-character-bound-review.md). For a primitive
nonprincipal character psi of odd conductor q, Gauss-sum orthogonality
gives Fourier coefficient magnitude `1/sqrt(q)` at unit frequencies
and zero at nonunits. For the latter assertion, primitivity supplies
a unit that fixes the reduced additive denominator but changes psi;
multiplication by that unit forces the additive sum to vanish.
Parseval then gives common Gauss-sum magnitude `sqrt(q)`.

Reduce a prefix length modulo q using the zero full-period sum.
The geometric sum at frequency h is bounded by
`1/abs(sin(pi*h/q))`. Pair h with q-h and use
`sin(pi*h/q)>=2h/q` for `h<=q/2`. The harmonic bound proves

    |sum_(a=1)^M psi(a)|<=sqrt(q)*(1+ln q).              (6)

If chi modulo N is induced by psi, let R contain the distinct
primes of N absent from q. Exact inclusion-exclusion is

    sum_(a=1)^M chi(a)
      =sum_(d|R) mu(d)*psi(d)*sum_(v=1)^floor(M/d) psi(v).

Each missing prime is at least seven and hence greater than four.
Keeping the conductor until after counting these terms gives

    4^omega(R)*q <= q*product_(p|R) p <= N.

Therefore every nonprincipal chi satisfies

    |sum_(a=1)^M chi(a)|<=sqrt(N)*(1+ln N).             (7)

The old proof used primes at least thirteen; its absorption needs
only primes greater than four. The principal conductor-one character
is not put into (6) or (7).

On units `f_N(N-x)=-f_N(x)`. Thus
`C_N(chi)=sum_(x mod N) f_N(x)chi(x)` vanishes for even chi,
including the principal character. For odd chi, separating even
representatives gives

    C_N(chi)=-2chi(2)*sum_(a=1)^((N-1)/2) chi(a).

Hence, for every character modulo N,

    |C_N(chi)|<=2sqrt(N)*(1+ln N).                      (8)

Put `K=<4>` in the finite abelian unit group G, with index d.
Every character eta of K extends to eta_tilde on G. Orthogonality
over the d characters psi trivial on K gives the exact formula

    sum_(h in K) f_N(c*h)eta(h)
      =eta_tilde(c)^(-1)/d
        *sum_(psi|K=1) psi(c)^(-1) C_N(eta_tilde*psi).

The coefficient magnitudes are `1/d`, so averaging preserves (8).
This uses neither `-1 in K` nor a small subgroup index. It includes
the trivial time character.

An interval indicator on `Z/PZ` has normalized zero Fourier
coefficient at most one and other magnitudes at most
`1/(P*abs(sin(pi*l/P)))`. Pair l with P-l. A possible unpaired
midpoint contributes at most `1/P`. The harmonic bound yields total
coefficient mass at most `2+ln P`. All frequencies are retained.
Combining this with (8) gives, for any interval of at most P steps,

    |sum f_N(c*4^v)|
      <=2sqrt(N)*(1+ln N)*(2+ln P).                     (9)

Apply (9) to (5), multiply by four, add three, and use `P<N`.
This proves (1). A nonzero mean on a general coset is already
covered by the zero-frequency term; no balance lemma is required.

## 5. Exact large-modulus budget

The exceptional theorem and `n<N` give

    |s_j| < A(N)*N+7+4W_K+4N/(K+1),
    A(x)=8*x^(-1/2)*(1+ln x)*(2+ln x).                 (10)

Take `N0=2^36` and `K=2000`. The positive exponential series gives
`exp(7/10)>sum_(h=0)^4 (7/10)^h/h!>2`, so `ln2<7/10`.
Integrating `1/x>1/2` on `(1,2)` gives `ln2>1/2`.
For `x>=N0`, the logarithmic derivative of A is

    -1/2+1/(1+ln x)+1/(2+ln x)<-1/2+1/19+1/20<0.

Therefore

    A(N)<=A(N0)<8*(131/5)*(136/5)/2^18
                     =2227/102400=:alpha.

The weighted mass is exactly `W_2000=37429276000/2001`.
Subtracting the bound in (10) from the desired budget gives

    (N-105)/36-[alpha*N+7+4W_2000+4N/2001]
      =(2477719/614707200)*N-199622831791/2668.

The coefficient is positive. At N0 the difference is exactly

    121361770248241/600300 > 0.

This proves (3). The constants supply a transparent sufficient cutoff,
not an optimal threshold. Choosing K on the cube-root scale in (2)
also gives a uniform `o(N)` total-memory estimate on these segments.

## 6. Exact quotient memory at an odd root

Let ell(X) count odd base-four digits of a nonnegative integer X.
The first q digits of `3/N` form `B_q=floor(3*4^q/N)`.
Complementing digits for `(N-3)/N` gives

    u_(2q+2)=-1+4q-8ell(B_q).                          (11)

Suppose the positive root occurs at odd phase `j=2q+3`.
Its coordinate is `(N+5)/2`, whereas the odd critical-orbit coordinate
is `6*4^q mod N`. Therefore

    Q=(12*4^q-5)/N is an integer, Q=3 mod 4,
    B_q=(Q-3)/4,
    s_j^0=-4q+8ell((Q-3)/4)+3.                         (12)

The preceding even high carry equals the root's low carry, zero,
which gives the constant three. In particular `s_j^0=3 mod 4`
is a deterministic value, not an arbitrary compatible residue.

The saved base-3507 path returns at phase 15: q=6, Q=7 and
ell((Q-3)/4)=1. Equation (12) gives its actual switch-free value -13.
At a positive odd root `r=1`, a bound `|s|<(m-1)/9` still allows
odd heights h=1 and h=3 in `2rho=2+s+hm`, with rho near m/2 or
3m/2. The budget (3) is `(m-24)/9`, even smaller, and still
does not remove those possibilities. Small odd-root memory is not an
extinction contradiction; a coupled-row or usable-window argument
is needed.

## 7. Exact balance in the non-antipodal 7021 family

For this modular lemma let `N=7021*7^r`, `r>=0`, and `K_N=<4>`.
The local orders at 7,17,59 are 3,4,29. The lifting coefficient
`(4^3-1)/7=9` is nonzero modulo seven. Binomial lifting gives
`ord_(7^(r+1))(4)=3*7^r`. These orders are pairwise coprime,
so CRT gives `|K_N|=348*7^r`.

Reduction modulo 7021 maps K_N onto K_7021, of size 348.
The kernel has size `7^r`, equal to the full unit-group reduction
kernel. Thus K_N, and its coset `-3K_N`, are complete inverse images
of their base counterparts.

The companion saves all 348 canonical residues of `-3K_7021` and
checks exactly 174 odd and 174 even. This is a finite exact base
lemma, not an extrapolation. Each base residue a has all lifts

    a+7021*l, 0<=l<7^r.

Both 7021 and `7^r` are odd. The parity signs alternate for an odd
number of terms, whose sum is exactly `f_7021(a)`. Summing fibers
therefore proves

    sum_(x in -3K_N) f_N(x)=0                          (13)

for every r. In particular r=4k gives the stationary-positive
valuation-three family `N_k=7021*2401^k`. Its formal cocycle repeats
after L spatial phases. This is a formal reference identity over the
full cycle; it does not extend a physical tail through critical sites.

There is no hidden antipodal replacement. The order of 4 modulo 59
is odd, so `-1` is absent. At the base modulus, the parity coordinates
at indices 1 and 175 are 7009 and 6183, both odd. Thus half-period
parity negation fails, and even time frequencies cannot be discarded.

For this family alone, (13) removes the zero time frequency in (9).
The remaining coefficient mass is at most `1+ln P`, giving the
optional bound `|s_j^0|<=8sqrt(N)(1+ln N)(1+ln P)+3`.
Complete balance by itself does not control partial sums.

## 8. Evidence and retained failed shortcuts

Run the new focused verifier:

```sh
python3 -B scripts/validate_odd_valuation_three_formal_memory.py
```

It checks unbounded coordinate-quarter margins, the exact rational
cutoff, the 348-residue base lemma, local order-lifting data, and
the quotient/carry cocycle against the saved 14-boundary base-3507
terminal segment. It reads existing reference data rather than
regenerating an old root or predecessor product. The character and
Fourier arguments are analytic proofs, not inferred from controls.

All 2281 frozen direct bindings of the selective checkpoint are checked
before and after validation. The new report binds each dependency.
Separate mathematical review, when available, is recorded separately.

Failed shortcuts retained here include importing the old exclusion
of the prime seven; inferring antipodality or odd-only Fourier support
from exact balance; treating balance as a small-prefix theorem;
dropping the zero time frequency for arbitrary cosets; and claiming
odd-root extinction from small memory despite the actual survivor.

