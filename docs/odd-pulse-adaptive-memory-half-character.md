# Half-character factorization and a weighted exceptional-gap budget

## Result and scope

In the qualifying odd-base pulse setting, write N=4m+9, L=ord_N(-2),
P=L/2, and J=P-2 as in the [adaptive-memory proof](odd-pulse-adaptive-memory-bound.md).
A sharper treatment of the same memory gives

    N>=2^28  =>  |s_t|<(N-105)/36                         (1)

for every actual history throughout the usable first critical half-arc.
Consequently every qualifying stationary-positive, two-critical,
valuation-two reference with N>=2^28 has complete first-site pulse
extinction by J-1, with either relative root parity. The qualifying
odd-root case uses the existing punctured balanced cover; an even-root
survivor contradicts the inherited centered memory barrier directly.

This supplement leaves the earlier 2^30 proof unchanged. It adds two
structural improvements: the incomplete character sums needed here are
exactly half-period sums, even after imprimitive inclusion-exclusion;
and short exceptional gaps must consume the same length budget as long
gaps. The second fact improves the leading uniform O(n^(2/3)) event
bound by a factor 3^(-1/3).

The conclusions have the same necessary L-pair inverse-prefix scope as
the earlier result. They imply its third normalized reset and fourth
avoiding-chain exclusion. Smaller qualifying moduli, unrestricted
auxiliary termination, all-width entry, earlier-window unreachability,
and ordinary Lychrel existence are not declared settled.

## 1. Exact half-sums survive imprimitive reduction

Let chi modulo N be an odd character induced by a primitive character
psi of conductor q. Let R be the product of the primes dividing N but
not q. Define

    S_chi(N)=sum_(a=1)^((N-1)/2) chi(a),
    S_psi(q)=sum_(a=1)^((q-1)/2) psi(a).

Inclusion-exclusion gives

    S_chi(N)=sum_(d|R) mu(d)*psi(d)
                         *sum_(v=1)^floor((N-1)/(2d)) psi(v).

Since d|N/q and all integers are odd, write N/d=q*h with h odd. Then

    floor((N-1)/(2d))=(q*h-1)/2
                    =q*(h-1)/2+(q-1)/2.

The complete primitive periods have sum zero. Every inner sum is
therefore the same half-sum, giving the exact factorization

    S_chi(N)=S_psi(q)*product_(p|R)(1-psi(p)).             (2)

In particular, a missing prime p with psi(p)=1 annihilates the half-sum.
For a uniform estimate use the upper bound 2^omega(R) on the product,
then apply the inherited conductor absorption
2^omega(R)*sqrt(q)<=sqrt(N).

The primitive conductor is odd and is a divisor of N. All its prime
divisors are one modulo four and at least thirteen, so q=1 modulo four
and q>=13. Since chi is odd, psi is odd and nonprincipal. These
properties will matter in the next section.

## 2. Pairing primitive odd frequencies produces cotangents and tangents

Put M=(q-1)/2 and theta=2*pi*h/q. Fourier inversion of a primitive
character has coefficients of magnitude 1/sqrt(q). Because psi is odd,
the coefficients at h and q-h are negatives of one another. Pair these
frequencies, choosing 1<=h<=M. The paired geometric sum is

    sum_(a=1)^M [exp(i*a*theta)-exp(-i*a*theta)]
      =2i*sum_(a=1)^M sin(a*theta)
      =i*[cos(pi*h/q)-(-1)^h]/sin(pi*h/q).

Its absolute value is

    cot(pi*h/(2q))     if h is odd,
    tan(pi*h/(2q))     if h is even.                     (3)

Only unit h actually occur. Including the other h gives an upper bound.
For 0<x<=pi/4,

    cot x<=1/x, tan x<=4x/pi.

The first follows from tan x>=x. The second is the chord bound for the
convex function tan x between zero and pi/4. Write q=4a+1, so M=2a.
The odd frequencies are 1,3,...,2a-1 and the even ones 2,4,...,2a.
Equations (3) therefore give

    |S_psi(q)|
      <=(1/sqrt(q))*[(2q/pi)*sum_(j=0)^(a-1)1/(2j+1)
                      +(2/q)*a*(a+1)]
      <=sqrt(q)*[(1/pi)*(2+ln a)
                       +1/8+1/(4q)-3/(8q^2)].          (4)

The odd harmonic estimate is the convex-integral bound established in
the preceding adaptive-memory proof. The even term uses the exact
identity 2a(a+1)/q=q/8+1/4-3/(8q). Keeping its constant term is
necessary; replacing it by q/8 would not follow from the chord bound.

Use a<q/4, pi>25/8, and ln 4>4/3. Since q>=13,
1/8+1/(4q)<=15/104<3/20. Formula (4) implies the convenient bound

    |S_psi(q)|<sqrt(q)*[(8/25)*ln q+109/300].            (5)

Indeed 109/300=(8/25)*(2/3)+3/20. The bracket multiplying 1/pi
in (4) is positive, so substitution of the rational upper bound for
1/pi has the correct direction.

Applying (2), conductor absorption, and q<=N gives

    |S_chi(N)|<sqrt(N)*B(N),
    B(N)=(8/25)*ln N+109/300.                           (6)

This is an estimate specifically for odd half-sums. No stronger bound
on arbitrary primitive prefixes is inferred from it.

## 3. Formal pulse memory with the half-sum bound

The complete parity-character sum is zero for even characters. For odd
characters its exact value is -2*chi(2)*S_chi(N), so (6) bounds its
magnitude by 2sqrt(N)B(N). The subgroup-extension step is a normalized
average, preserving this same bound for complete twisted sums along
K=<4>.

The antipodal parity sequence has no even time frequencies. The already
proved odd-frequency prefix norm is at most

    (2/pi)*(1+(1/2)*ln(P/2))
      <(16/25)*(1+(1/2)*ln(P/2)).

The formal-memory cocycle multiplies the parity sum by four and adds a
term of magnitude at most three. Consequently

    |s_t^0|<(128/25)*sqrt(N)*B(N)
                         *(1+(1/2)*ln(P/2))+3
            <(128/25)*sqrt(N)*B(N)
                         *(1+(1/2)*ln(N/12))+3,         (7)

where P<N/6 is the inherited order bound. The new multiplier is
4*2*(16/25)=128/25. Equation (7) uses complete Fourier pairing and
complete conductor absorption before bounding the time interval.

## 4. Charge the length of every exceptional gap

The unit-gap theorem gives, for each k>=2 below the order, at most
C_k=28k+20 possible gap starts. On a particular path let e_k count
gaps of length k and let G=sum e_k=E-1. Their total length is at most
n, and e_k<=C_k. For any K>=1,

    G<=n/(K+1)+sum_(k=2)^K (1-k/(K+1))*e_k
      <=n/(K+1)+W_K,                                    (8)

because a gap longer than K already contributes at least one to its
length divided by K+1. Actual gap lengths remain below the order even
when K is chosen larger; unused upper bounds only enlarge the estimate.
Here

    W_K=sum_(k=2)^K (1-k/(K+1))*(28k+20)
       =(14/3)*K^2+(58/3)*K-48+48/(K+1).                (9)

For clarity, the two polynomial sums behind (9) are

    V_K=14K^2+34K-48,
    T_K=sum_(k=2)^K k*(28k+20)
       =(28/3)*K^3+24K^2+(44/3)*K-48,
    W_K=V_K-T_K/(K+1).

Thus, with no exceptional-gap truncation error,

    E<=1+W_K+n/(K+1).                                  (10)

This is a real upper bound; taking its floor is optional. If E=0 the
inequality is immediate and the preceding definition G=E-1 need not
be used. Ordinary boundaries inside a gap remain fully allowed.

The leading optimal choice is K approximately (3n/28)^(1/3), giving

    E <=14*(3n/28)^(2/3)+O(n^(1/3)).                   (11)

Rounding K to the nearest positive integer changes only the lower-order
term. The preceding unweighted argument had leading coefficient
42*(n/28)^(2/3); their ratio is 3^(-1/3). This is an improved upper
bound, not a claimed attainable event density.

For the pulse, n=t-2<P<N/6 and |s_t-s_t^0|<=4E. Combining (7) and
(10) gives the reusable all-history estimate

    |s_t|<(128/25)*sqrt(N)*B(N)*(1+(1/2)*ln(N/12))
                          +7+4W_K+2N/(3*(K+1)).        (12)

## 5. Rational cutoff at N0=2^28

The preceding proof certifies pi>25/8, ln 2<347/500, ln 12>49/20,
and ln 12<3 with finite rational series. At N0=2^28,
sqrt(N0)=2^14 and ln N0<2429/125. The formal-memory coefficient in
(7) is therefore less than

    (128/25)*[(8/25)*(2429/125)+109/300]
              *[1+((2429/125)-(49/20))/2]/2^14
      =2342464219/120000000000.                        (13)

The normalized coefficient decreases for all N>=N0. Its logarithmic
derivative is

    -1/2+1/(ln N+109/96)+1/(2+ln(N/12)).

Here ln N>28*(2/3)>18 and ln 12<3, so the derivative is less than
-1/2+1/18+1/17<0. Thus the rational coefficient in (13) holds
uniformly above the cutoff.

Choose K=167. Then

    W_167=2799922/21, 2/(3*(K+1))=1/252.

Subtract the resulting right side of (12) from S=(N-105)/36. The
exact difference is

    (3602750467/840000000000)*N-14933195/28.             (14)

Its coefficient is positive. At N0 the margin is

    506943471155623/820312500 > 0.                      (15)

This proves (1). The selected K is the exact integer minimizer of
W_K+N0/(6*(K+1)). Consecutive differences are

    (28K+72)/3-(N0+288)/(6*(K+1)*(K+2)),

strictly increasing in K. At K=166 and 167 they are respectively
-224194/10521 and 73418/10647, proving the minimizer claim.

## 6. Extinction composition and validation

For odd roots, N>=2^28 is greater than 2112, so S=(N-105)/36
satisfies all exact core, local-size, and late-terminal conditions of
the punctured balanced-cover proof. Its arithmetic encounter theorem
is independent of L. All earlier exceptional histories are already
included in (1), and the same final-phase audit gives extinction by
J-1.

For even roots, the compulsory even signed-root phase lies between 7
and P-4. The inherited centered barrier requires every survivor of the
preceding and root columns to have |s_t|>=m-4=(N-25)/4. But

    (N-25)/4-(N-105)/36=(2N-30)/9>0.

This contradicts (1) and yields extinction by t+1<=P-3=J-1. The
conclusion therefore does not require reusing an older cutoff's numerical
memory estimate for the even-root case.

Run the new exact companion:

```sh
python3 -B scripts/validate_odd_pulse_adaptive_memory_half_character.py
```

It checks the polynomial gap identities, the integer minimizer, every
rational coefficient and cutoff margin, selected imprimitive prefix
reductions, and selected rational chord/harmonic counts. It also checks
its preceding adaptive-memory report and all that report's source
bindings without rerunning its entry point. The sine, character, and
Fourier arguments are analytic proofs; no numerical character sampling
is used as evidence for them. All 2189 frozen direct bindings are
preserved. No historical raw replay, broad modulus scan, or test suite
is rerun.
