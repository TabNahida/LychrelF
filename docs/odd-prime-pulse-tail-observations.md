# Exploratory tails at large prime-power parameters

## Status and purpose

This annex records a **producer-only** computation at 26 explicit large
parameters. It is separate from the certified
[pulse-memory package](odd-pulse-memory.md). It has no independent raw
replay, no uniform extinction conclusion, and no new ordinary Lychrel
claim. The purpose is to exercise the proved local reduction at sizes
where constructing the complete stationary root word is impractical,
and to identify a focused next odd-base proof problem.

The [prime-power family theorem](odd-prime-power-families.md) proves

    b_k=(1781^k-7)/2,  L_k=204*1781^(k-1).

For k=1 modulo four these bases are stationary-positive, have two
critical sites, and have v2(b_k+5)=2. The critical separation is
L_k/2=102*1781^(k-1). We selected exactly

    k=1,5,9,...,101.

This is a finite parameter list, not a census, and its success does not
establish the next parameter or the whole family.

## What was computed

After complementing the first critical site to the A model, start at
relative phase two with the certified seed

    reference first carries and pending digit: (0,1,2m-2),
    retained inner first carries: (0,0),
    projected outer rows: (1,0,e,(m-1)/2), e in {0,1}.

Continue the stationary reference using

    k'=b*(1+d)-2k-1+c-2D,

selecting the unique next high carry D with a legal stationary-class
range. No root orbit is enumerated. For each interior reference target,
the inner first carries update by A=d_* and D=(r'-a) modulo two; the
outer row reads either C or C+m, where C=(r'-a-D)/2+b*d_*.

The script retains every projected outer row produced by the certified
normalized inverse relation. It preserves the endpoint exchange
rho'=tau_b(y-rho), where tau_b interchanges -1 and b. It stops when the
frontier is empty, a new reference endpoint prevents use of the
interior-tail theorem, or **10000 processed columns** have been reached.
All three statuses are represented explicitly in the output. Layer
counts include the initial two-state projected frontier; relative phases
are measured from the first critical site, whose phase is zero.

The result records the script, documentation, and dependency hashes,
the full layer-count sequence for every parameter, exact decimal base
values, the column cap, and any exceptional normalized endpoints.
These provenance checks do not replace independent arithmetic replay.

## Observations

All 26 selected frontiers became empty before the second site's boundary
at relative phase L_k/2-2. The largest base has 1090 bits. At most 16
projected rows were retained at any sampled layer. Representative values
are:

| Exponent k | Relative extinction phase |
| ---: | ---: |
| 1 | 29 |
| 5 | 83 |
| 9 | 99 |
| 13 | 140 |
| 21 | 227 |
| 101 | 1091 |

The complete list is in
[the exploratory result](../results/odd_prime_pulse_tail_scout.json).
No exceptional outer normalized endpoint was observed. Neither the
observed 16-state bound nor the apparent relation between extinction
phase and bit length is a theorem. The base-887 case overlaps an
independently certified control; that overlap does not certify the
other 25 cases.

## Next proof target and endpoint caveat

The next odd-base target is to control the one-row pulse tail uniformly,
ideally across every stationary-positive two-critical valuation-two
base, with this infinite family as a concrete test case. A sufficient
result would empty the isolated first-site length-one pulse before
the second-site boundary. The proved three-history reduction would
then supply the missing third normalized reset.

The residual coordinate already has the exact two-step congruence

    (delta_(j+2)-d_(j+2))-(delta_j-d_j)
        =4d_j-2+2(z_(j+1)-z_j) modulo m

at even relative phase j, where delta is the outer normalized offset
and z is its second-carry switch. This identifies an accumulated
reference-carry discrepancy as the remaining memory. A proof must
retain raw carry legality and the exceptional endpoint terms, or prove
that those endpoints are impossible in the intended scope. Their
absence from these samples does not justify replacing tau_b by the
identity or deleting the z terms. A surviving tail of the incoming
superset would require further analysis; it would not automatically
be a root-reachable counterexample to the reset.

## Reproduction

```sh
python3 -B scripts/scout_odd_prime_pulse_tails.py
```

The script locates the repository from its own path and supports
`--output PATH` for a separate replay. It imports the certified pulse
transition function; it is therefore a new producer computation, not
an independent validator. The certified package files remain unchanged.
