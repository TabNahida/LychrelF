# Independent review of same orbit arithmetic and terminal margins

## Verdict

The [arithmetic proof](odd-pulse-same-orbit-arithmetic-bounds.md) passes
independent review at the hashes below. The exact order identity,
weighted-squareful consequences, fixed-cofactor argument, and terminal
phase computations have the stated quantifiers. No correction is requested.

The integrating parent read the proof and companion, independently checked
the algebra and asymptotic implications, and called the small arithmetic
functions read-only. All returned objects match the saved report: 28
local-order controls, four mixed orders, sixteen terminal classes, the
11701 example, and every endpoint margin. All eight source bindings match.
No producer entry point, historical raw replay, broad scan, or old suite
was run in this review.

## Exact order and asymptotic statements

The local orders are d_p*p^max(e_p-w_p,0), with p coprime to d_p.
Their global lcm is therefore lcm(D,M), not generally DM. The control
N=3^2*7^2 has D=6, M=21, and L=42, which correctly detects the
absorbed factor three. Under e_p>=2w_p, reduction to W preserves
the two required subgroup memberships and gives ord_W(-2)=D. W
need not satisfy the original base congruence for the packing proof.

The signed packing bound D>=4*ln(W/2)^2/ln(20)^2 is valid because
W>2 in this class. With bounded gcd(D,M), it multiplies the lifted
factor N/W. Monotonicity of sqrt(N)/(1+ln N) on the relevant range
justifies evaluating the worst bound at N=W^2. The separate bounded-W
case uses L>=N/W and makes the eventual statement uniform over
varying supports. The explicit split at X=2^(5400C) and cutoff
2^(21600C+4) is loose but valid; all logarithmic inequalities have
the required strict directions.

If odd support primes lie in [Q,2Q], divisibility q|(p-1) would
force p-1>=2q>=2Q, contradicting p<=2Q. Thus the no-absorption
conclusion is correct, including the interval endpoints. It does not
prove the existence of qualifying moduli on arbitrary chosen supports.

For fixed odd cofactor A, the local prime-power order gives the
stated bound independently of absorption at primes of A. For large
Q=p^w_p, differentiating sqrt(x)/(c+ln x), c>2, makes x=1 the
minimum for x>=1. Packing then forces the ratio to diverge. Bounded
Q leaves a finite prime support and is covered by the prior theorem.
Neither argument assumes the absence of Wieferich primes.

## Terminal calculation and its scope

The coordinates at P-4 and P-6 are respectively 3/64 and 3/256
modulo N. Inverting N modulo those denominators gives the sixteen
listed residue classes. The exact correction cannot cross a core
endpoint at the stated N bound. The prime 11701 really has critical
logarithm 1606 and both late core hits, so subgroup membership alone
does not eliminate the terminal issue.

The A interval is shifted from C by (N-1)/2. Substitution into all
four reflected three-column intervals gives exactly the eight margin
pairs in the source. For N>=3 they follow from 3N>=16S+143.
The all-history budget S=F(P-6)<5L/3 and N>=60L+105 imply the
local size and margin conditions, and the three columns end exactly
at J-1. The companion also recomputes the four-column core inclusion
requirements N>=32S+328 and N>=16S+252 used in the separate
balanced-cover composition. These computations resolve P-6, not P-4
on their own.

The later uniform large-N theorem subsumes these sufficient extinction
classes. Their exact arithmetic identities and independent derivation
remain useful. No auxiliary or ordinary dynamics conclusion is asserted
beyond the stated reference hypotheses.

## Reviewed hashes

| Source | SHA-256 |
| --- | --- |
| docs/odd-pulse-same-orbit-arithmetic-bounds.md | 7f11a943cc89303ed9da845a9cc63b6b49f4ff775c21d1d7ff84b7a7a7d92a79 |
| scripts/odd-pulse-same-orbit-arithmetic-controls.py | 087807c65dd461f6db2a2add2302463c9124a1dd63495e4fa048795f7af1e880 |
| results/odd-pulse-same-orbit-arithmetic-controls.json | 1187ea53e8c0ee34e66f1ad89b0aa1f5469128bcf9a8c99295484d66c405cb35 |

Only this new review was written. The frozen 2156 bindings and 2145
distinct non-overview paths were preserved.
