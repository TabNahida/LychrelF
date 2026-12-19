# Two valuation-two critical sites: reset observations and an unresolved case

This is an exploratory continuation of the frozen
[single-critical depth theorem](odd-single-critical-depth.md). It records
complete finite prefix scouts, a reduction using that theorem's local
lemma, and the precise reset condition that remains unproved. It asserts
no uniform fourth-layer exclusion for two critical sites, no actual
fourth-entry witness, and no arbitrary auxiliary-Q termination result.

Let b=2m+1>=51 be stationary-positive, let its stationary root word S have
L radial pairs, and suppose there are exactly two critical sites and
v2(b+5)=2. Then m=3 modulo four. Order the critical phases as i1<i2.
The [interval classification](odd-interval-pulses.md) gives nine possible
first intermediate words P, indexed by interval lengths
(ell1,ell2) in {0,1,2}^2. The choice (0,0) is S. A fourth avoiding chain
would require three complete necessary predecessors of a nonzero P.
Every carry switch and every terminal carry is allowed in the scouts.

## 1. A reduction at the first critical site

The critical coordinates are opposites: 4w_A=-3 and 4w_D=3 modulo
N=2b+7. A critical root orbit makes both 3 and 5 units modulo N, since
their gcds with N must agree. Consequently the root multiplier -2 has
order L, and the exponent taking one critical coordinate to the other
is L/2. The two circular gaps are therefore equal. Each is at least
seven: a gap d<=6 would force N to divide (-2)^d+1, whose nonzero absolute
value is at most 65, whereas N>=109.

Before i1-2 no critical reference state has occurred. The frozen
noncritical invariant therefore supplies exactly the same incoming-stack
superset as in the single-critical reset proof. If ell1 is nonzero, the
first site's seven-column window is also unchanged by the second site's
selection: its first possible changed column is i2-2>=i1+5, after the
window's last column i1+4.

Thus the already proved local calculations apply to this first window.
For ell1=1 its threefold predecessor product is empty by phase i1+5;
for ell1=2 its twofold predecessor product is empty there. In particular,
neither case can supply a fourth avoiding chain, regardless of ell2.
This deduction uses the unbounded frozen local lemma and the spacing
argument, not extrapolation from the three controls below.

The unresolved selections are therefore (0,1) and (0,2), where the only
selected interval ends at the second critical site. The first critical
reference state is then still present in the earlier prefix, and can
affect higher inverse rows even though P itself equals S there.

## 2. Complete finite scouts through the existing census range

The frozen interval census contains exactly three eligible bases through
2001:

| Base | L | Critical phases | First empty phase for (0,1) | First empty phase for (0,2) |
| --- | ---: | --- | ---: | ---: |
| 887 | 204 | 12,114 | 119 | 118 |
| 1455 | 972 | 310,796 | 801 | 800 |
| 1983 | 476 | 80,318 | 323 | 322 |

For each base, all eight nonzero interval selections were pulled back
through three raw inverse rows from all eight choices of Q exterior
roots. Every resulting full-root product was empty. If ell1=1, extinction
occurred at i1+5. If ell1=2, the three-row scout became empty already at
i1+4. This earlier extinction of that particular three-row product is a
finite observation; the frozen two-row local theorem only needs i1+5.

These are complete necessary-language checks at three fixed bases. They
exclude actual fourth-entry examples there, but do not prove a uniform
two-critical theorem or give a finite-center upper bound at shorter widths.
No finite center was inferred from a surviving intermediate frontier.

## 3. The old reset set is too small at the second site

For selections (0,1) and (0,2), the three-row frontier at i2-2 has exactly
64 states in each control. Forty-eight lie outside the single-critical
16-state reset superset. Thus reusing that old reset without modification
would discard reachable histories.

Complement all digits and carry bits when the second critical site is D,
so its local reference is the critical-A model. Put R=(7m+3)/4. In all
three controls the 64-state frontier is exactly the following set, with
rows ordered from the one reading P outward:

    row 0: (1,1,0,f0,R+f0),
    row 1: (1,1,0,f1,R+f1),
    row 2: (a,d,e,f2,R-e+f2),

where f0,f1,a,d,e,f2 are independent bits. Every row has normalized value
rho=p+e-f=R. The additional freedom is in the outermost first-carry pair.
The observations do not prove this enlarged reset uniformly. In
particular, a proof must rule out other normalized values left by the
earlier critical history; finite matching state counts are insufficient.

## 4. Reproduction and remaining work

The scout uses the frozen independent `integer_columns` implementation
from `scripts/validate_odd_single_critical_depth.py`. Starting with every
depth-three tuple of Q roots, process the desired P from outside inward.
For each column, recursively take every inverse edge in the first row,
feed its input symbol as the next row's required output, and repeat for
all three rows. Retain the full target carry tuples. Stop only when the
frontier is empty or the complete root word has been processed. Repeating
for all eight selections and the three tabled bases reproduces the finite
results. To reproduce the boundary observation, process S only through
the first i2-2 columns and compare the entire frontier with the displayed
64-state set, after the specified complementation.

The working scripts and complete layer counts were saved during discovery
as `/tmp/q2_nu2_scout.py`, `/tmp/q2_nu2_scout.json`, and
`/tmp/q2_nu2_boundary.py`, `/tmp/q2_nu2_boundary.json`. These temporary files
are discovery aids, not durable certificate premises. The exact frozen
column engine and procedure above identify the computation independently
of those temporary paths.

The next useful step is either an enlarged reset theorem covering every
earlier critical history, or a counterexample to that reset in a larger
base. A proof must then propagate the complete enlarged set through the
second critical window. The present three-base observations alone settle
neither obligation.
