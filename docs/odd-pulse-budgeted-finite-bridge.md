# A general memory budget and exact finite pulse bridges

## Results and scope

The balanced orbit theorem can use any proved all-history memory budget;
its encounter argument does not require that budget to be proportional
to the full orbit length. This note isolates the exact interface. It also
records complete raw extinction certificates for the nine candidates in
the new bounded-order arithmetic classification. These two tools support
both the analytic and finite parts of the remaining odd-root problem.

Throughout, a qualifying reference is stationary-positive, has exactly
two critical sites, and satisfies v2(b+5)=2. Write b=2m+1>=51,
N=4m+9, L=ord_N(-2), P=L/2, and J=P-2. Phase zero is the first
critical A site, after complementation if necessary. Phase is an inward
spatial coordinate. The result concerns the complete phase-two pulse
superset in the necessary L-pair inverse-prefix relation, with unrestricted
terminal carries. Its extinction gives the inherited third normalized
reset and fourth avoiding-chain exclusion.

The frozen predecessor is the balanced checkpoint, SHA-256
4ebf9a1dc4286607ffb21bc8c1eacbcb0926771698e9bfb8684ac1d12c8f9b18.
No inherited proof or report is changed. This continuation supplies no
new ordinary reverse-and-add Lychrel construction.

## 1. The balanced theorem with an arbitrary memory bound

**Budget theorem.** Let the relative root be odd and N>1280. Suppose
every surviving history at every even phase 2<=t<=P-6 has |s_t|<=S,
where S>=1 is real. If

    S<=Smax(N)=min((N-328)/32,(N-105)/36),          (1)

then the complete first-site pulse is extinct by J-1.

The [frozen balanced theorem](odd-pulse-balanced-orbit-cover.md) already
proves a punctured-core encounter for 3K/N, with K=<4> and 3K=5K.
The proof uses neither L nor S in the finite graph. At even phases the
actual reference is w_t=-3*4^((t-2)/2) modulo N, and antipodality puts
an encounter among phases 2,4,...,P. The only required finite-base
inequalities are

    N>=32S+328, N>=16S+252, N>=36S+105,
    3N>=16S+143.                                  (2)

The first and third follow immediately from (1). For the second,
16S+252<=(N-328)/2+252=N/2+88<=N, since N>1280.
For the last, 16S+143<=N/2-21<3N. Thus (1) implies all of (2).

An encounter by P-8 is in the exact four-column region; one at P-6
is in the exact three-column region and ends at P-3=J-1. The frozen
terminal calculation excludes P, P-2, and P-4. All parity and seed
residue hypotheses are unchanged. If P<10, the only possibilities
P=2,6 would force N<=40 by signed packing, contrary to N>1280.
Hence every budget phase and every required local window is defined.

The equality case in (1) is allowed: the imported local interval
theorems have weak endpoint and size inequalities, with integer
rounding. S need not be an integer. The argument retains all histories
before the selected fatal window; it never replaces them by a
boundary-free scalar model.

The difference between the two terms of (1) is

    (N-328)/32-(N-105)/36=(N-2112)/288.

Consequently Smax(N)=(N-105)/36 for N>=2112. The convenient smaller
choice S=(N-328)/36 is also valid throughout N>1280. This allows a
uniform analytic memory estimate to use the balanced encounter directly,
without a separate long-orbit distribution estimate.

## 2. Complete raw inversion for the finite candidates

For the nine moduli listed below, we enumerate every outer raw row
from the complete phase-two superset

    (1,0,e,f,(m-1)/2-e+f), e,f in {0,1}.           (3)

The [exact inner-row reduction](odd-pulse-memory.md) allows the two
output symbols C_t and C_t+m. Decode the ordinary stationary coordinate
w_t as (c,d,r), and its successor as (d,D,r'). Then

    C_t=3m+1-md-r-c-D at even phases,
    C_t=m-1-r+(3m+2)d at odd phases.               (4)

No boundary row is discarded. The raw frontier stores all five
coordinates (a,d_outer,e,f,p), rather than only a normalized value.
For each output y and every target Boolean tuple (A,D,E,F), solve

    2x=y-p-a-D-e+b*(A+d_outer+E),
    u=x+a-b*A, v=x+D-b*d_outer,
    low=u+v+e-b*E, p'=u+v+F-b*f.                 (5)

Retain exactly the integral solutions with 0<=x<=2b-2 and all
p,u,v,low,p' in [0,b-1]. Equation (5) enumerates every possible
target tuple, so it is complete. Each local edge set is additionally
compared with the frozen independent sum-and-difference solver

    u+v=y-p-e+b*E, u-v=a-D+b*(d_outer-A).

The two methods agree on every tested source/output pair, including
empty edge sets. The saved report contains all frontier rows and
all edges, permitting exact reconstruction of the finite certificates.

| N | First empty phase | Raw edges |
| --- | ---: | ---: |
| 6661 | 13 | 136 |
| 8389 | 14 | 176 |
| 9829 | 33 | 616 |
| 11701 | 25 | 688 |
| 20101 | 14 | 120 |
| 23269 | 14 | 120 |
| 57781 | 18 | 168 |
| 82021 | 16 | 144 |
| 484069 | 23 | 272 |

All nine are empty strictly before J-1. Every preceding frontier
is nonempty, so the listed phases are exact for this complete outer
superset. None of these particular frontiers reaches a normalized
boundary, but the inversion includes boundary possibilities throughout;
their absence is an outcome, not a hypothesis. There are 2440 raw
edges in total, with at most 32 rows in any one frontier.

The stationary reference is independently classified by its integer
carry recurrence, beginning at (c,d,p)=(0,0,1), rather than by accepting
the arithmetic candidate labels. It returns to its root, has exactly
two critical sites, and its period equals ord_N(-2). The script also
checks the odd relative root membership condition directly.

## 3. Why a finite bridge can establish a bounded-order theorem

The raw certificates alone prove extinction for these nine individual
moduli. Exhaustiveness requires the separate signed-gcd arithmetic
classification. Its bound is on L, not on N: for L=4h with h odd,
the actual root relation forces N to divide one of the two integers

    gcd(4^h+1,3^h-5^h), gcd(4^h+1,3^h+5^h).

After exact divisor enumeration, order, membership, positivity, and
stationary legality checks, that classification gives precisely the
nine candidates above for h<=2001, hence L<=8004. Once its source
bindings are integrated, these raw certificates supply a second
finite extinction route alongside its direct four-column witnesses.
This is a bounded-order theorem without an upper bound on the modulus;
it is not an exhaustive classification of all N below an analytic cutoff.

The earlier small members 6661 and 8389 already had archived
certificates. They are included in this new targeted nine-member
cross-check to make the complete bounded-order bridge reproducible
with one raw implementation. No historical census or broad parameter
scan is rerun, and the new targeted work is reported explicitly.

## 4. Reproduction and remaining scope

```sh
python3 -B scripts/validate_odd_pulse_budgeted_finite_bridge.py
```

The companion verifies the rational budget implications, stationary
classification, modular orders, complete raw frontiers, equality of
both local inversion methods, and the preserved predecessor bindings.
It records hashes of the proof dependencies. The unbounded budget
theorem follows from Section 1 and the frozen balanced proof; the
raw enumeration supports exactly the nine displayed finite cases.

Lowering a sufficient memory cutoff and eliminating a complete
bounded-order range constrain different parts of the unresolved set.
Neither replaces all-width entry, finite-center realization, or a
connection to new ordinary Lychrel constructions.
