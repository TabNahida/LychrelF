# Actual fourth entry and an exact conditional bound in base 3507

## 1. Result and retained-width meaning

In base b=3507, let S be the stationary radial root word of the auxiliary
retained-width map

    v=c+R_n(c),      Q(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

Leading zeros are retained. This root word has L=696 pairs, one critical
site at zero-based phase 681, and nu=v2(b+5)=3. For an actual finite source
of initial width n>=1392=2L, **if S is ever reached, first entry occurs
within four maps**. There is an actual source of width 1393 whose first
entry is exactly at time four, so this conditional bound is sharp in this
base.

This is a theorem for base 3507. It does not supply a uniform bound for
all valuation-three bases, a bound for sources narrower than 1392, a
globally minimum witness width, automatic entry into S, arbitrary Q
termination, or an ordinary reverse-and-add Lychrel number. The map Q
and its retained-width S prefix are the same auxiliary objects used in
the frozen [interval theorem](odd-interval-pulses.md).

## 2. Reducing the complete upper bound to three products

Write Pre for the necessary length-696 inverse-prefix relation. It
includes every raw carry choice, both Q root states, and unrestricted
terminal carries. It imposes no finite-center closure, so every actual
Q map from a source of width at least 1392 supplies such a path.

The interval theorem says that in a complete chain W2 -> W1 -> S, the
intermediate W1 is one of S,P1,P2,P3. With m=1753 and critical phase
i=681, the nonzero height interval of P_ell is

    h_j=-(-1)^(i-j),   i-ell+1<=j<=i,
    h_j=0 otherwise,  (P_ell)_j=S_j+m*(h_j+h_(j+1)).      (1)

The critical site is A. The classification is complete: these are all
the possible intermediates, not a selected family of examples.

The certificate exhausts the following raw inverse products:

| Output word | Inverse rows | First empty phase | Maximum layer size | Total state occurrences |
| --- | --- | --- | --- | --- |
| P2 | 2 | 686=i+5 | 48 | 10756 |
| P3 | 3 | 684=i+3 | 816 | 51472 |
| P1 | 4 | 692=i+11 | 10368 | 290448 |

Each becomes empty strictly before the complete word ends at phase 696.
Suppose there were five avoiding maps ending in S. Its last non-S word
must be one of P1,P2,P3. The P1 case supplies a fourfold predecessor of
P1; the P3 case supplies a threefold predecessor of P3 after discarding
the earliest row; and the P2 case supplies a twofold predecessor of P2
after discarding two early rows. Each contradicts the corresponding
empty product. Hence the complete fifth avoiding prefix language is
empty. No assumptions about the other intermediate words are needed.

Actual Q maps increase width by one. If a source of width n>=1392 first
entered S after time four, its last five maps would give the excluded
avoiding chain, with enough width for all 696 raw pairs. This proves the
conditional upper bound. It allows trajectories that never enter S.

## 3. Complete raw columns and independently compared layers

A raw row state is (a,d,e,f,p). For required output y and target carry
bits (A,D,E,F), the producer recovers the input x from

    2x=y-p-a-D-e+b*(A+d+E),
    u=x+a-bA,       v=x+D-bd,
    low=u+v+e-bE,   p'=u+v+F-bf.                         (2)

It retains exactly the choices with integer x, 0<=x<=2b-2, and legal
digits u,v,low,p'. Every bit tuple is tried. Input from an inner row
becomes the required output of the next row. The depth-d initial layer
is the full Cartesian product of the two Q roots

    (0,0,1,0,0), (0,0,1,1,1).

At every phase, all resulting full carry stacks are retained. No pruning
by a preferred path, first-carry alignment, finite center, or stationary
input is used. The only early stopping condition is an empty layer.

To avoid repeatedly serializing identical tuples, the certificate interns
five-component row states, then ordered stacks of row-state indices, and
finally records every complete layer as stack indices. This is a lossless
representation of sets, not a sample or a graph quotient. The checker
requires unique rows and stacks, valid indices, no unused table entries,
and no duplicate members within a layer.

The independent checker uses the frozen, separately derived
sum/difference raw-column engine:

    u+v=y-p-e+bE,      u-v=a-D+b*(d-A),
    x=u-a+bA,         p'=u+v+F-bf.                       (3)

It starts from all actual roots, rebuilds every successor set, and compares
each decoded saved layer with the entire independently generated set.
It also reconstructs the stationary root by its ordinary carry recurrence,
checks every stationary self-output column using (3), and locates the
unique critical site. Across the three products it compares 2065 layers,
352676 state occurrences, and 2062 spatial stack columns.

The checker imports no arithmetic from the new producer. Its frozen
sum/difference engine and independent stationary recurrence are bound as
prerequisites. The connection from these finite exhaustive calculations
to the all-width conditional theorem is the argument in Section 2;
there is no proof-assistant formalization claim.

## 4. A complete four-map finite witness

An accepted triple predecessor of P1 supplies prefixes

    W4 -> W3 -> W2 -> P1 -> S.

The producer finds a deterministic full path through this complete
triple product and selects the terminal stack admitting the center below.
All four full carry paths, all five complete radial prefixes, and all five
literal digit states are saved. A prefix path alone would not establish
finite realizability; the following center closes every row.

The four terminal row states, ordered from W4 toward S, are

    (0,0,0,0,826),
    (0,0,1,1,871),
    (1,0,0,0,1),
    (0,0,1,0,0).                                        (4)

For center word z and a row (a,d,e,f,p), add z to its reversal with
incoming carry a and require outgoing carry d. Add the resulting word
to its reversal with incoming carry e and require outgoing carry f.
Append pending digit p. All words below are written least-significant
digit first:

| Time | Center word | Total retained width |
| --- | --- | --- |
| 0 | [232] | 1393 |
| 1 | [928,826] | 1394 |
| 2 | [2,2,871] | 1395 |
| 3 | [1747,8,1747,1] | 1396 |
| 4 | [3497,3,4,3497,0] | 1397 |

For example, the first center row sends 232 to 464 to 928 and appends
826. In the second row, [928,826] first becomes [1754,1754]. Its second
addition with incoming one gives [2,2] with outgoing one, and appending
871 gives [2,2,871]. The third and fourth rows are checked by the same
explicit digit equations; all eight center addition passes are replayed.

Let x_0,...,x_695 be the saved radial sums of W4 and put

    low_j=min(x_j,3506),     high_j=x_j-low_j.

The source digit word is

    [low_0,...,low_695,232,high_695,...,high_0].           (5)

Each component is a legal base-3507 digit. Formula (5), together with
the saved full W4 word, specifies one exact finite integer and its
retained width, without requiring a several-thousand-digit decimal
literal in this document.

The producer applies actual arbitrary-precision integer Q arithmetic
four times. The independent checker instead adds the full digit word
and its reversal using incoming carry zero, rejects first-sum overflow,
performs the second addition using incoming carry one, and appends its
outgoing bit. It compares every emitted digit with the saved next state.
There are four literal maps and 11156 checked digit-addition columns.

For each time the checker recomputes all 696 radial pairs and the center,
then compares the prefix with S. The flags are exactly

    [false,false,false,false,true].                     (6)

Concrete non-S discrepancies already occur at these positions:

| Time | Phase | Actual radial sum | S sum |
| --- | --- | --- | --- |
| 0 | 0 | 1751 | 3504 |
| 1 | 679 | 4821 | 3945 |
| 2 | 679 | 5698 | 3945 |
| 3 | 680 | 876 | 2629 |

Thus (6) is actual first entry at time four. Together with the complete
upper products it proves sharpness for this base. The witness has width
1393; no claim is made about the existence of a width-1392 fourth-entry
source or any smaller source.

## 5. Exploration that led to the result, and failed extensions

The old interval certificate contains nine positive single-critical
bases with nu>=3: all such controls through 2001 and the targeted base
2555. Every nonzero interval in those nine controls has empty double
predecessor language. That sample suggested a possible depth-two bound,
but the larger complete-root scout refuted the extrapolation.

A producer scout through base 30001 covered 125 qualifying bases and
506 nonzero interval cases. Only 3507 and 22155 had nonempty double
predecessor products; in both, lengths one and three survived. These
bounded census totals are exploratory and are not an independently
certified all-base classification or a premise of this package's theorem.
They can be reproduced with the following complete-product scout:

```python
from itertools import product
from lychrelf.auxiliary_stationary_rays import modular_orbit, root_cycle
from lychrelf.odd_auxiliary_growth import ROOTS, inverse_edges

totals = [0, 0]
survivors = []
for base in range(51, 30002, 8):
    orbit = modular_orbit(base)
    m = base // 2
    sites = [j for j, w in enumerate(orbit['orbit'])
             if w in (m+3, 3*m+6)]
    if not orbit['positive'] or len(sites) != 1:
        continue
    walk = root_cycle(base)
    stationary = [row['input_symbol'] for row in walk]
    nu = ((base+5) & -(base+5)).bit_length()-1
    totals[0] += 1
    for size in range(1, nu+1):
        totals[1] += 1
        phase = sites[0]
        h = [0]*(len(walk)+1)
        for j in range(phase-size+1, phase+1):
            h[j] = (2*walk[phase]['state'][0]-1)*(-1)**(phase-j)
        word = [s+m*(h[j]+h[j+1]) for j, s in enumerate(stationary)]
        states = set(product(ROOTS, repeat=2))
        for y in word:
            states = {(q1,q2) for s1,s2 in states
                      for x,q1 in inverse_edges(base,s1,y)
                      for _,q2 in inverse_edges(base,s2,x)}
            if not states:
                break
        if states:
            survivors.append((base,size,len(states)))
        inverse_edges.cache_clear()
print(totals, survivors)
```

The larger survivor 22155 has nu=4, L=972 and critical phase 942. Further
producer scouts found its P1/P3 triple products empty at phases 961/945,
and P2/P4 double products empty at phases 947/956. This would give a
necessary depth-three bound after independent certification. No new
literal center in that base, or theorem about that base, is asserted here.

The old nu=3 local survivor at b=51 did not by itself show complete-root
reachability, and b=51 has two critical sites. The present b=3507 example
resolves those two limitations with full roots and an actual finite center.

A second tempting extension also failed. For nu=3 the critical-A reset
boundary is A(r=(m-9)/8) at phase i-3; the next normalized values are
(7m+5)/4 and (m-1)/2. The earlier single-critical reset argument extends
to that boundary, giving 2^(d+1) boundary stacks at depth d. However,
the base-3507 extinction of the P1 depth-four product at i+11 does not
extend unchanged to every parameter in that same short local window.
An affine scout with m=256t+r, r=1 mod8, m>=1535 retained nonempty
parameter domains at i+11. For residue r=33 its state-domain counts were

    32,256,800,192,448,288,288,512,928,1568,352,224,288,320,128.

This refutes that fixed-window emptiness proposal. It does not establish
a complete fifth-entry path or an actual longer-delay source in any base.
Neither these affine scouts nor the broad bounded census replace the
independently checked base-3507 calculations in Sections 2-4.

## 6. Artifacts, checks, and preservation

The [producer](../lychrelf/odd_higher_valuation_entries.py) saves three
complete products and the actual witness. The
[independent checker](../scripts/validate_odd_higher_valuation_entries.py)
exposes `check_scope(data)` with identical scope requirements for the
certificate and report, and an explicit `BOUND_FILES` source inventory.
The [certificate](../results/odd_higher_valuation_entries_certificate.json.gz)
contains all reachable layers, full carry paths, and literal digit states;
the [report](../results/odd_higher_valuation_entries_validation.json) records
the independently checked metrics.

```sh
python3 -B scripts/certify_odd_higher_valuation_entries.py
python3 -B scripts/validate_odd_higher_valuation_entries.py
python3 -B -m unittest tests.test_odd_higher_valuation_entries -v
```

Focused tests include complete positive verification and rejection of
missing/duplicate states, altered pending digits, wrong intervals,
premature extinction, unused archive entries, missing products, changed
stationary roots, false scope extensions, and corrupted literal digits,
centers or carry paths. They also check deterministic witness construction
and agreement of certificate/report scope.

The pinned predecessor is `results/periodic_checkpoint_verification.json`,
SHA-256 `d0b5b6106baafa716a9a7840fa93463c2beb4ae2879e1a311f6d18bdb4b8a68f`.
All 3544 non-overview bindings are preserved. Every file in this package
is new; the earlier interval, single-critical, and periodic packages
remain unchanged. No literature priority claim is made.
