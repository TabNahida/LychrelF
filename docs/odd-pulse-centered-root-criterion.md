# A centered congruence criterion for even signed-root extinction

## Result and scope

The even two-column barrier can retain more information than the absolute
memory bound used in the [infinite-family theorem](odd-pulse-family-extinction.md).
For a compulsory signed-root visit at even relative phase t, orient
the exact memory and its formal center by the root sign epsilon:

    sbar=epsilon*s, sbar0=epsilon*s_t^0, epsilon in {-1,1}.

Every actual two-column survivor must satisfy

    sbar=3 modulo four,
    sbar modulo 4m in T={m-4,m,3m-6,3m-2}.             (1)

In particular survival requires |s|>=m-4, slightly stronger than the
previous m-6 threshold. More precisely, put

    kappa=floor((t-2)/3),
    A={((v-sbar0)/4) modulo m : v in T},
    D=min_{a in A} min(a,m-a), taking 0<=a<m.          (2)

If D>kappa, the complete seed tail is empty by phase t+1. The test
allows arbitrary earlier ordinary or exceptional boundary contacts.
It is sufficient, not an exact test of raw path existence.

All fourteen even visits among nineteen archived arithmetic controls
pass (2). Three of them fail the earlier uncentered visit-specific
magnitude criterion. This is a bounded application of a proved
criterion; no claim is made that every even visit in every qualifying
base satisfies it. The five odd visits are outside its hypotheses.
The existing infinite-family proof and its certificate are unchanged.

## 1. Assumptions and the oriented residue

Use the stationary-positive, two-critical, valuation-two pulse reduction
with b=2m+1, m>=27 and m=3 modulo four. Relative phase zero is the
first critical A site, after complementing the reference when needed.
The seed is at phase two, and the relative endpoint is J=P-2, with
P the critical half-period. The [critical-root cocycle](odd-pulse-critical-root-cocycle.md)
gives a unique signed-root visit at 7<=t<=P-4. This note assumes t
is even. Thus its preceding and root columns both lie in the valid
noncritical tail, and t+1<=J-1.

Write the signed-root coordinate as epsilon*5/2 modulo N=4m+9. At
the positive root its reference normalized value is r=1; at the
negative root it is r=2m-1. Complementation at the negative root
sends rho to 2m-rho, r to 1, and (s,h) to (-s,-h). Consequently the
positive orientation always has exact lift

    2rhobar=2+sbar+hbar*m, hbar odd.                  (3)

For t=2n+2 the exact formal root formula is

    s_t^0=4n-8*ell(B)-epsilon,
    B=floor(3*4^n/N),

where ell counts the odd base-four digits. Thus sbar0=-1 modulo four.
Every actual memory is s_t=s_t^0+4Z_t, so sbar=3 modulo four even
after exceptional histories. Here the signed correction theorem gives

    sbar=sbar0+4*eta, eta=epsilon*Z_t,
    |eta|<=kappa.                                    (4)

The formal center is determined by the reference orbit. It is not a
free parameter chosen to make the sufficient criterion pass.

## 2. Filter the root survivors by their exact modulo-four class

The [two-column theorem](odd-pulse-root-window.md) gives the necessary
positive-orientation root-layer set

    rhobar in V={m-2,m-1,m,m+1,2m+1}.                (5)

It includes the preceding column. Starting arbitrary fibers at the
root itself would not justify (5). Earlier boundary contacts do not
invalidate it, because its proof uses the necessary raw normalized
law, including the exchange of -1 and b.

For each value in (5), substitute sbar=2rhobar-2-hbar*m. The odd
height has two possible classes modulo four. Since m=3 modulo four,
exactly one class yields sbar=3 modulo four:

| rhobar | Required hbar modulo four | sbar modulo 4m | Minimum possible absolute representative |
| --- | ---: | --- | --- |
| m-2 | 3 | 3m-6 | m+6 |
| m-1 | 1 | m-4 | m-4 |
| m | 3 | 3m-2 | m+2 |
| m+1 | 1 | m | m |
| 2m+1 | 3 | m | m |

This proves (1). The representatives are positive and less than 4m
for m>=27. Their distances to zero on the residue circle of length
4m give the last column. The least distance is m-4. In particular,
the formerly minimal m-6 possibility has the wrong modulo-four
class and cannot occur on a seed history.

The table is exact as arithmetic applied to the necessary set (5).
It does not assert that every listed value, height, or memory is
reachable by a legal raw path, or that m-4 is attained by an actual
critical-seed survivor. These distinctions matter when interpreting
failure of the sufficient criterion.

## 3. The centered interval test

Combine (1) and (4). For some v in T, any surviving history must obey

    sbar0+4*eta=v modulo 4m.

Both v and sbar0 are three modulo four. The difference v-sbar0 is
therefore divisible by four as an integer, and the congruence is
equivalent to

    eta=(v-sbar0)/4 modulo m.                        (6)

This is exact division of an integer congruence. It does not treat
four as a unit modulo 4m. Each class in (6), represented by a in
[0,m-1], has a member in the closed interval [-kappa,kappa] exactly
when min(a,m-a)<=kappa. Hence every class misses the interval exactly
when D>kappa. In that case no actual path can pass both columns, and
the frontier is empty at t+1<=J-1.

The simpler sufficient inequalities are

    |s_t^0|+4*kappa < m-4,                           (7)
    2t-3+4*kappa < m-4.                             (8)

Equation (7) retains the exact center but discards the residue
locations; (8) additionally replaces that center by its worst-case
bound. Either implies (2). The full modular criterion can exclude
an interval lying between other admissible residue classes, even
when it is not contained in the symmetric interval (-(m-4),m-4).
No claim is made here that an actual seed orbit realizing that extra
advantage has been found.

If D<=kappa, the criterion is inconclusive. The admissible correction
may still be unrealizable by legal exceptional columns, or its
associated root values may fail raw carry conditions. Similarly,
the odd-root local witnesses in the root-window note cannot be
tested by (1): their local output alphabets are different. Local
witnesses also need not satisfy the seed-centered band (4).

## 4. Bounded arithmetic controls

The input is the previously archived file
`results/odd_pulse_critical_root_cocycle.json`, SHA-256
`1dc13cd24766aab3ceed2feeddfcf908b180f3c4fe7566f60b9f6ccfe6e80362`.
Its nineteen formal root memories were independently reconstructed
from exact integer quotient digit counts before evaluating the new
criterion. No raw tail or root-to-seed history was replayed.

The fourteen even visits give:

| Base b | Root phase t | Oriented center sbar0 | kappa | Nearest admissible correction distance D | Margin D-kappa |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 887 | 90 | -9 | 29 | 109 | 80 |
| 1455 | 176 | 3 | 58 | 180 | 122 |
| 1983 | 158 | -17 | 52 | 244 | 192 |
| 2295 | 746 | 87 | 248 | 264 | 16 |
| 2447 | 354 | 15 | 117 | 301 | 184 |
| 2703 | 556 | 35 | 184 | 328 | 144 |
| 2823 | 292 | 3 | 96 | 351 | 255 |
| 3495 | 174 | -49 | 57 | 425 | 368 |
| 4247 | 354 | 23 | 117 | 524 | 407 |
| 4727 | 268 | 35 | 88 | 581 | 493 |
| 5463 | 984 | 67 | 327 | 665 | 338 |
| 5927 | 662 | 127 | 220 | 708 | 488 |
| 6015 | 294 | -17 | 97 | 748 | 651 |
| 7743 | 1030 | -89 | 342 | 946 | 604 |

The previous visit-specific bound 2t-3+4*kappa<m-6 passed eleven of
these. The centered criterion adds bases 2295, 2703 and 5463. Merely
replacing m-6 by m-4 in that worst-case bound still passes only eleven.
All fourteen also satisfy the simpler centered bound (7), so this
finite table demonstrates the benefit of retaining the exact formal
center, not an additional observed advantage of the full residue test.
The latter is an independently proved refinement available for future
arithmetic controls.

The five inapplicable odd visits occur in bases 3327, 4191, 4911, 5847
and 10047. They are not counterexamples to this sufficient theorem.
The fourteen individual conclusions follow from the criterion and
their exact arithmetic data; no completeness of the nineteen-base
selection or unbounded extrapolation is claimed.

## 5. Reproducible read-only finite calculation

Run the following from the repository root. It reads the archived
arithmetic data, recomputes every formal memory, and prints the table
above. It creates no new files and imports no raw column solver.

```sh
python3 -B - <<'PY'
import json
from pathlib import Path

data = json.loads(Path('results/odd_pulse_critical_root_cocycle.json').read_text())
old_passes, centered_passes, magnitude_passes, added, odd = 0, 0, 0, [], []
for item in data['controls']:
    root = item['signed_root_visit']
    b, t, eps = item['base'], root['phase'], root['sign']
    m, N, n = (b-1)//2, 2*b+7, root['n']
    assert t == 2*n+2+(t % 2)
    numerator = 6*4**n+5*eps if t % 2 == 0 else 12*4**n-5*eps
    assert numerator % N == 0
    assert numerator//N == int(root['quotient_decimal'])
    B = 3*4**n//N
    assert B == int(root['quotient_digits_decimal'])
    remaining, ell = B, 0
    while remaining:
        ell += (remaining % 4) % 2
        remaining //= 4
    s0 = 4*n-8*ell-eps if t % 2 == 0 else -4*n+8*ell+3*eps
    assert s0 == root['memory'] == root['predicted_memory']
    if t % 2:
        odd.append(b)
        continue
    center, kappa = eps*s0, (t-2)//3
    assert center % 4 == 3
    T = (m-4, m, 3*m-6, 3*m-2)
    assert all((v-center) % 4 == 0 for v in T)
    residues = [((v-center)//4) % m for v in T]
    D = min(min(a, m-a) for a in residues)
    old = 2*t-3+4*kappa < m-6
    centered, magnitude = D > kappa, abs(s0)+4*kappa < m-4
    assert not magnitude or centered
    old_passes += old
    centered_passes += centered
    magnitude_passes += magnitude
    if centered and not old:
        added.append(b)
    print(b, t, center, kappa, D, D-kappa)
assert (old_passes, centered_passes, magnitude_passes) == (11, 14, 14)
assert added == [2295, 2703, 5463]
assert odd == [3327, 4191, 4911, 5847, 10047]
print('Counts:', old_passes, centered_passes, magnitude_passes)
print('Additional certified even visits:', added)
print('Odd visits outside the criterion:', odd)
PY
```

Separate direct substitutions at m=27,31,443,1147 checked the residue
table, its m-4 minimum, and interval/congruence equivalence. Those finite
checks supplement Sections 1-3; the proof does not depend on their
parameter cutoff. No prerequisite document or certificate is modified.
