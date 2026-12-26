# Decimal returns with fixed ends

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

A period of 48 ordinary additions cannot give a decimal return with exactly 12 new digits. This obstruction holds for all finite end lengths. The proof also gives an intermediate necessary condition for any return with one new digit per four additions. The [next appendix](../appendix-strict/README.md) eliminates equality altogether.

## What returns

Write $T(n)=n+\mathrm{rev}_{10}(n)$, using ordinary integer reversal. In phase $t$ write a word, most significant digit first, as $`H_t\,d_t^k\,L_t`$. The superscript means repetition of one digit. Each end has length at most $W$. The ends can have different lengths, and either may be empty. The end words and the repeated digit are periodic in $t$ with some period $`p>0`$, which need not be minimal.

[`Shape.Returns`](DecimalRun.lean) requires one pair of canonical words for each phase, with middle counts $k,l\ge 2(W+3)$, for which $T$ takes the input to the next phase's output. The length change is $`\delta_t\in\{0,1\}`$. Every $p$ consecutive changes sum to $g$. The witnesses need not agree between successive phases. In particular an eventual orbit following these phases with a growing middle supplies such witnesses by going far enough along the orbit.

These are necessary conditions for this particular construction. They carry no assumption that a phase avoids palindromes. They do not classify general orbits, several simultaneous growing runs, or repeated blocks of length greater than one.

## How the obstruction works

1. [DecimalColumn](DecimalColumn.lean) derives the column equations from integer addition. [DecimalEdges](DecimalEdges.lean) reads the two ends outward to inward. Three additional agreeing pairs past the end bound suffice to determine the continuation by the middle digit. [DecimalTape](DecimalTape.lean) describes the resulting arrays with time indexed by the integers. The two extreme middle digits cannot recur.
2. For outer digit sum $q$, let $h=\lfloor\log_2 q\rfloor$. The [endpoint inequality](DecimalRate.lean) gives $`1+h_t\le4\delta_t+h_{t+1}`$. Summation gives $p\le4g$. Equality forces, up to phase, three ordinary steps and an overflow, repeated indefinitely. [DecimalResidues](DecimalResidues.lean) sums the two ends modulo 9. At equality, if $9\nmid g$, the middle digit must alternate between 3 and 6.
3. Group the four time steps. A radial cut records the low and high carries of the three ordinary steps, the low carry of the overflow step and a delayed high digit adjusted by its carry. [DecimalStep](DecimalStep.lean) gives a complete inverse of the local relation. [DecimalReturn](DecimalReturn.lean) derives a path of such cuts from the two-ended arrays.
4. [DecimalLayers](DecimalLayers.lean) propagates allowed time sequences one radial layer outwards. Every arc on a two-sided walk must have both a predecessor and a successor. Pruning keeps every such walk. Through the first three layers the outside cut is absent. At layer four, every surviving arc has its first layer unchanged from the constant inner cut. Hence any longer path would allow deletion of an innermost layer, contradicting minimality. [DecimalObstruction](DecimalObstruction.lean) performs both finite checks inside the Lean kernel.

Consequently, equality would require $9\mid g$ and $36\mid p$. With $(p,g)=(48,12)$ this is impossible. This argument avoids any width or graph-size cutoff on the original return.

## Reproduce

Run from the extracted outer directory with Lean 4.35.0 installed. All Python commands in these appendices assume Python 3.11 or later. Each saved replay checks the exact hashes of its dependencies and replays the stored terms. Omitting `--saved` builds fresh proof terms from the included sources before replay.

~~~sh
python3 -I -B appendix-decimal/verify_decimal.py --saved
python3 -I -B appendix-decimal/verify_decimal.py
~~~

[Signatures](statements.txt) · [29 targets and negative controls](formal_audit.json) · [Source replay](../decimal-source.log) · [Saved replay](../decimal-saved.log)
