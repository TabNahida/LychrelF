# Uncertified quaternary Q period-five scout

## Status

A separate compiled exploratory run exhausted the reachable ten-layer Q
carry product for the comparison

    radial(Q^10(C)) = (2)^5 radial(C).

It found no accepted center outside the frozen two-map language L_1.
This run is **not an independently verified period-five certificate**.
It did not save the complete graph, and the new period-four checker has
not been extended to reconstruct its graph. The established theorem in
[the period-four proof](quaternary-period-four.md) remains L_4=L_1;
no L_5=L_1 theorem is claimed here.

The exact scout output was:

    states = 21,453,810
    labelled edges = 25,090,800
    accepted state/center combinations = 144
    accepted state/center combinations outside L_1 = 0

The run finished below its explicit 30,000,000-state resource cap. It
exhausted all discovered states, rather than terminating at that cap.
`/usr/bin/time` reported 15.15 elapsed seconds and 1,630,064 KiB peak
resident memory in this environment. These timings are observations,
not reproducibility requirements or mathematical premises.

## Method and limits

The scout composes ten exact paired-column Q relations and carries a
five-symbol comparison queue initially containing only twos. It also
tracks the frozen 41-state DFA for L_1. All 1,024 choices of Q roots
are initialized. A graph state contains ten six-bit carry rows, the
queue, and the DFA state. Ten rows occupy 60 bits and fit the source's
64-bit carry representation.

For each state it checks the empty center and central digits zero
through three. The middle algorithm deletes the first Q layer
recursively: an even center produces a digit for the remaining stack;
an odd center produces a pair that passes through the remaining layers
before their updated middle is closed. This is the same orientation
used by the independently checked period-four Python validator. It is
not the forward whole-suffix algorithm used by the final period-four
C++ producer.

The exact executable source used for this exploratory run is preserved
as [scout_quaternary_period_five.cpp](../scripts/scout_quaternary_period_five.cpp).
It is research scaffolding, not a general command-line interface. Its
supported reproduction below uses period five and the same cap. In
particular, do not pass period six or higher: its fixed 64-bit packed
carry storage cannot represent twelve six-bit rows. It reads the DFA
from the specific temporary path `/tmp/qperiod_dfa.txt`.

The aggregate result is a useful feasibility observation for a future
complete period-five certificate. The graph would be substantially
larger than the 1,094,574-state period-four certificate. Any future
all-width claim must retain and independently reconstruct the full
reachable graph or supply a different complete proof. No period-
independent collapse is inferred from this experiment.

## Reproduction

Run from the repository root:

```sh
python3 - <<'PY'
from lychrelf.quaternary_auxiliary_defects import growth_dfa
_, rows, even, odd = growth_dfa()
with open('/tmp/qperiod_dfa.txt', 'w') as stream:
    stream.write(str(len(rows))+'\n')
    for i, row in enumerate(rows):
        mask = int(even[i])+sum(1 << (x+1) for x in odd[i])
        stream.write(' '.join(map(str, row))+' '+str(mask)+'\n')
PY
g++ -O3 -std=c++17 scripts/scout_quaternary_period_five.cpp -o /tmp/qperiod5_scout
/usr/bin/time -f 'elapsed=%e peak_kib=%M' /tmp/qperiod5_scout 5 30000000 > /tmp/qperiod5_scout_result.txt 2> /tmp/qperiod5_scout_log.txt
cat /tmp/qperiod5_scout_result.txt
```

The final standard-output line is:

    21453810 25090800 144 0

Progress lines go to the log. The code returns status two and prints
`CAPPED` if it stops before exhaustion. A capped run would support no
language-inclusion conclusion. Even the completed run recorded here
remains an uncertified scout pending the independent checks described
above. It makes no ordinary Lychrel existence assertion.
