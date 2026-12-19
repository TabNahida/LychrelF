# Same-orbit arithmetic: squareful support and terminal phases

## Results and scope

This package adds two arithmetic consequences of actual odd-root
membership, and a separate exact terminal-phase lemma. All extinction
statements concern the existing qualifying stationary-positive,
two-critical, valuation-two first-pulse problem. They retain arbitrary
earlier boundary histories and conclude extinction by `J-1`. They do
not prove ordinary Lychrel existence or unrestricted odd-base extinction.

1. The lifting formula has the exact global form
   `L=lcm(D,M)=DM/gcd(D,M)`. Combining it with signed packing proves
   eventual extinction for weighted-squareful moduli with bounded
   `gcd(D,M)`, even with varying prime support. Support primes in one
   factor-two interval automatically satisfy `gcd(D,M)=1`.
2. For every fixed cofactor A, all sufficiently large qualifying
   `N=A*p^e`, with `p` prime, `p` not dividing A, and `e>=2w_p`,
   are extinct. The prime p can vary, and Wieferich primes are allowed.
3. A sufficiently deep four-column core hit at the late even phase
   `P-6` already lies in the three-column region, and is usable.
   The phase `P-4` remains a genuine obstruction to inferring a usable
   hit from just one antipodal pair of full-orbit hits.

The baseline is `results/short_orbit_pulse_checkpoint_verification.json`,
SHA-256 `f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e`.
Its 2156 direct bindings and 2145 distinct paths are preserved. No
inherited file, broad scan, large orbit, or raw history is replayed.

## 1. Exact global order and the absorption factor

For each odd prime p dividing N, write

    N=product p^e_p,
    d_p=ord_p(-2),
    w_p=v_p(2^(p-1)-1),
    W=product p^min(e_p,w_p), M=N/W,
    D=lcm_(p|N) d_p.

The [proved lifting law](odd-pulse-fixed-support-extinction.md) is

    ord_(p^e_p)(-2)=d_p*p^max(e_p-w_p,0).             (1)

Because p does not divide d_p, the local product in (1) is the lcm
of its two factors. Taking the lcm over primes, the prime-power
factors in M are pairwise coprime. Thus, exactly,

    L=lcm(D,M)=D*M/gcd(D,M).                         (2)

The factor `gcd(D,M)` records the possible absorption of local orders
by lifted powers at other support primes. Simply multiplying D and M
would be incorrect in general. For example, at `N=3^2*7^2`, one has
`D=6`, `M=21`, `gcd(D,M)=3`, and `L=42`, not 126. This example is
only a control of (2), not a qualifying pulse modulus.

Suppose now that every `e_p>=2w_p`. Then

    W=product p^w_p, N>=W^2, ord_W(-2)=D.           (3)

For an actual odd-root modulus, reduction from N to W preserves
`-1 in <4>` and `3/5 in <4>`. The local order has two-adic valuation
two at every support prime: if `L=4u`, u odd, and `(-2)^(L/2)=-1`,
then a local order dividing L must also have precisely that valuation.
Consequently `D=4v`, v odd, and `<4> modulo W` has size `D/2`.
The number W need not itself satisfy the original base congruence;
the following packing requires only these inherited group properties.

## 2. Packing on the unlifted part

The [signed packing argument](odd-pulse-short-orbit-symbolic-obstructions.md)
applies modulo W. If `2*4^a*5^b<W`, all signed integers

    +/-4^i*3^j*5^(b-j), 0<=i<=a, 0<=j<=b,

are distinct modulo W and lie in one coset of `<4>`. Unique prime
factorization proves distinctness as integers, and the strict bound
below W/2 excludes both equal-sign and opposite-sign modular collisions.
Therefore `D>=4(a+1)(b+1)`. Taking
`a=b=floor(sqrt(D/4))` in the contrary case gives

    W<=2*20^floor(sqrt(D/4)),
    D>=4*ln(W/2)^2/ln(20)^2.                        (4)

This lower bound remains logarithmic squared. Its new use is to
multiply the lifted square-root-scale contribution M in (2), when
the absorption factor is controlled.

## 3. Weighted-squareful moduli with bounded absorption

Fix a positive integer C. Suppose the modulus is qualifying and odd
root, every `e_p>=2w_p`, and `gcd(D,M)<=C`. Equations (2)-(4) give

    L>=D*N/(C*W).

The function `sqrt(x)/(1+ln x)` increases for `x>e`. Since `N>=W^2`,

    L/[sqrt(N)(1+ln N)]
      >=D/[C(1+2ln W)]
      >=4ln(W/2)^2/[C*ln(20)^2*(1+2ln W)].          (5)

The last expression tends to infinity with W. If W stays bounded
while N tends to infinity, the simpler `L>=N/W` gives the same
conclusion. The [antipodal extinction theorem](odd-pulse-antipodal-cutoff.md)
therefore applies to every sufficiently large modulus in this class.
There is no bound on the number of support primes.

An intentionally loose fully explicit version is

    N>=2^(21600*C+4)                                (6)

under the hypotheses above. To check it, put `X=2^(5400*C)`. If
`W<=X`, then `N>=16W^4` and the existing fixed-support document's
criterion applies. If `W>X`, use `ln2>1/2`, `ln20<3`, and `W>=4`
in (4) to obtain `D>ln(W)^2/9`. Then (5) is strictly greater than
`ln(W)/(27C)>100`. This exceeds the required

    200/3 + 50/[3*sqrt(N)*(1+ln N)].

The elementary logarithm bounds can be proved from the integral of
1/x on [1,2] and the exponential series at 3, respectively. The
companion checks the rational exponential-series lower bound. The
qualitative advance is the exponent condition and varying support;
the very large cutoff (6) is not claimed to be practical or sharp.

### A support condition that prevents absorption

If every support prime lies in one interval `[Q,2Q]`, then no support
prime q divides `p-1` for another support prime p. Otherwise, as p
and q are odd, `(p-1)/q` is a positive even integer. It follows that
`p-1>=2q>=2Q`, contrary to `p<=2Q`. Since `d_p` divides `p-1`,

    gcd(D,N)=1, and hence gcd(D,M)=1.                (7)

Thus (6) with C=1 applies to all qualifying odd-root moduli whose
support lies in such an interval and whose exponents satisfy
`e_p>=2w_p`. For non-Wieferich support primes, this requires only
exponent two, in contrast to the earlier uniform exponent-three
criterion. A qualifying modulus is not necessarily a perfect square:
the inequalities on exponents do not force all exponents to be even.
No existence theorem for infinitely many qualifying varying supports
is inferred from the support interval condition alone.

## 4. One varying prime with a fixed cofactor

Fix a positive odd integer A and consider qualifying odd-root moduli
`N=A*p^e`, with `p` not dividing A and `e>=2w_p`. Put

    Q=p^w_p, x=p^(e-2w_p), d=ord_p(-2).

The local order alone gives `L>=d*Q*x`, and `N=A*Q^2*x`. Reduction
to Q permits exactly the packing proof of Section 2 with D replaced
by d. Hence

    L/[sqrt(N)(1+ln N)]
      >=d*sqrt(x)/[sqrt(A)*(1+ln A+2ln Q+ln x)].     (8)

For Q sufficiently large, the right side is minimized over real
`x>=1` at x=1, by differentiating `sqrt(x)/(c+ln x)` with
`c=1+ln A+2ln Q>2`. By packing, the resulting lower bound tends
to infinity as Q tends to infinity. If Q stays bounded, p belongs
to a fixed finite set, and the inherited fixed-support theorem
handles all sufficiently large exponents. This proves eventual
extinction for this class without any absorption-factor hypothesis.
Neither primality of N nor a non-Wieferich assertion is used.

## 5. Exact late phases and the four-column core

Use the canonical critical A phase zero with `w_0=-3/4 modulo N`,
and put `P=L/2`, `J=P-2`. Since `(-2)^P=-1`,

    w_(P-4)=3/64 modulo N,
    w_(P-6)=3/256 modulo N.                         (9)

For q=64 or 256, the canonical residue is

    w=(a_q*N+3)/q, a_q=-3*N^(-1) modulo q.          (10)

Consider the limiting four-column region in normalized w coordinates,
with every endpoint moved inwards by `1/512`:

    C: [57/512,91/512], D: [165/512,199/512],
    A: [313/512,347/512], B: [421/512,455/512].       (11)

For `N>=7`, the small corrections in (10) cannot change which
denominator-256 or denominator-64 grid points belong to (11).
For `N=5 modulo16`, the exact classifications are

    P-4 core hit iff a_64 in {9,41}
                 iff N=21 modulo32;
    P-6 core hit iff a_256 in {41,89,169,217}
                 iff N modulo256 in {53,69,181,197}. (12)

Both phases are core hits when `N modulo256` is 53 or 181. The
single known qualifying modulus `N=11701`, with `L=2340`, is in
the latter class; both a values equal 41. Its local ratio exponent
is 1606, an even number, so it really has odd-root membership.
It is not legitimate to exclude both late phases from the core
merely by imposing the known subgroup hypotheses.

## 6. A P-6 core hit is already a usable three-column hit

In terms of N and an incoming absolute memory bound S, the exact
[three-column intervals](odd-pulse-robust-interval-union.md) are

    C: [(7N+4S+41)/64, (11N-4S-3)/64],
    D: [(21N+4S+35)/64, (25N-4S-9)/64],
    A: [(39N+4S+9)/64, (43N-4S-35)/64],
    B: [(53N+4S+3)/64, (57N-4S-41)/64].             (13)

These are real endpoint inequalities on the integer w; ceiling and
floor conventions therefore introduce no further error. Substituting
`w=(aN+3)/256` for the four P-6 values in (12) gives the following
necessary and sufficient endpoint inequalities for its indicated
interval:

| a | Interval | Lower endpoint condition | Upper endpoint condition |
| ---: | :---: | --- | --- |
| 41 | C | 13N>=16S+161 | 3N>=16S+15 |
| 89 | D | 5N>=16S+137 | 11N>=16S+39 |
| 169 | A | 13N>=16S+33 | 3N>=16S+143 |
| 217 | B | 5N>=16S+9 | 11N>=16S+167 |

For `N>=3`, every row follows from `3N>=16S+143`. Use the actual
all-history budget

    S=F(P-6)=2(P-6)-3+4floor((P-8)/3)<5L/3,

with `P>=10`. The convenient short-orbit condition

    N>=60L+105                                      (14)

implies both `m>=9S+24` and `3N>=16S+143`. The three columns
from `t=P-6` end at `P-3=J-1`, so this hit is usable. This conclusion
retains every earlier ordinary or exceptional boundary history.

The P-4 terminal problem is narrower. If `N=21 modulo64`, its
P-4 hit has a_64=9, whereas the P-6 values are
`a_256 in {9,73,137,201}`, all outside (11). If `N=53 modulo64`,
its P-4 hit has a_64=41. Here N modulo256 equal to 53 or 181
gives a usable P-6 hit, while residues 117 and 245 do not. No
uniform usable-hit theorem is proved by these neighboring phases.

## 7. Failed shortcuts and reproducibility

The common signed gcd restriction
`N | gcd(4^h+1,3^h-sigma*5^h)` and synchronized local signs do not,
by themselves, provide a sufficient general lower bound on L.
The generators 4 and 3/5 have multiplicative rank two; the torsion
generator -1 does not create a third independent packing direction.
The improvement here comes from retaining the exact lifted factor M.
Dropping the bound on `gcd(D,M)` in Section 3 is not justified.

The terminal calculations likewise show why a full-orbit core hit
cannot automatically be called a four-column usable hit. A proof
using whole-orbit coverage still needs either a hit away from P-4,
enough distinct antipodal hits, or another terminal argument.

The subsequent [independent balanced-cover review](odd-pulse-same-orbit-arithmetic-balanced-review.md)
supplies such an argument: remove tiny bands around the P-4 terminal
coordinates and prove a hit in the remaining set by an exact integer
dual certificate. With the P-6 lemma above, this proves all sufficiently
large qualifying odd-root first-pulse extinction. The weighted-squareful
results remain independent arithmetic consequences, although that later
uniform auxiliary result subsumes their extinction conclusions.

Run:

```sh
python3 -B scripts/odd-pulse-same-orbit-arithmetic-controls.py
```

The companion checks selected exact order and lifting controls,
the absorption counterexample, the 16 residue classes modulo256,
the eight terminal endpoint inequalities, the rational constants,
and the single 11701 arithmetic certificate. The all-parameter
proofs are the arguments above, not extrapolations of those controls.
