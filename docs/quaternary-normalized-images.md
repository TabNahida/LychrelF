# The exact normalized-image language for quaternary Q

## 1. Result and role in the period problem

Retain leading zeros and define

    h=c+R_n(c),
    Q(c,n)=(h+R_n(h)+1,n+1), provided h<4^n.

A radial word records opposite-digit sums, followed by the central digit
at odd width. Let S=(2). The normalization N deletes every exterior S
pair. Radial equivalence concerns these sums and the central digit;
it does not identify arbitrary literal digit splits with a Q image.

**Exact image theorem.** The radial descriptions of all finite normalized
images N(Q(C)) form a regular language recognized by the 234-state
complete deterministic automaton in the certificate. For every word W
in this language, including the empty word, there is a finite source D
of width width(W)+5 such that

    radial(Q(D)) = S^3 W.                              (1)

Conversely, a radial word with no initial S pair belongs to the language
if Q(D) has radial description S^3 W for some D. Three is the smallest
uniform padding bound: the even word W=(0,4,0,2) has such a preimage
with three S pairs, but has no preimage with zero, one, or two S pairs.

The earlier normalization proof excluded the prefix 01 from every
normalized image. This theorem replaces that necessary restriction by
an exact finite recognizer, with a constructive preimage bound. It is
available for intersecting candidate normalized cycles with the actual
image language, without an unbounded existential search over padding.
It does not prove that all normalized cycles are fixed, decide ordinary
reverse-and-add survival, or construct an ordinary Lychrel number.

A second result explains why directly copying the P prefix-potential
argument cannot settle the normalized Q problem. There is no function
of just the first three radial symbols that strictly decreases whenever
those symbols change under every successful same-width normalized Q^2
map between normalized images. Section 5 gives exact finite witnesses.

## 2. Saturation after three exterior pairs

The exact one-Q carry state is q=(c,d,e,f,k). Its paired-column equations
are

    s+c  = u+4c',       s+d' = v+4d,
    u+v+e = a+4e',      u+v+f' = z+4f,
    output = a+k,      next q = (c',d',e',f',z).        (2)

The first four coordinates are bits, and k,u,v,a,z are digits 0,...,3.
The roots are (0,0,1,0,0) and (0,0,1,1,1). The roots enforce the
no-overflow condition in the first addition. These local equations and
the exact center closures below characterize complete Q additions.

Starting from both roots, read an output symbol two and retain every
possible input symbol and every legal inward carry choice. Let A_k be
the resulting carry set after k output twos. Direct finite reconstruction
gives

    |A_0|=2, |A_1|=4, |A_2|=8, |A_3|=16,
    A_0 subset A_1 subset A_2 subset A_3,
    A_4=A_3=F,
    F={(c,d,e,f,1-e+f): c,d,e,f in {0,1}}.             (3)

This is an exhausted local relation, not a fitted sequence. The
independent validator enumerates all four inward bits in (2), verifies
every listed set, and verifies the fixed-point equality A_4=A_3.
Induction now gives A_k=F for all k>=3 and A_k subset F for all k.
Each state of F is reachable after exactly three output twos, so F is
both a necessary boundary set and a sufficient boundary set.

## 3. Exact closure and the constructive bound

For an even source with no remaining digit, closure is possible exactly
when c=d and e=f. Its output center is k. For an odd source center x,
closure is possible exactly when

    2x+c = z+4d,       2z+e = a+4f,
    0<=z,a<4,                                        (4)

and the final output pair is a+k.

Suppose a positive-width normalized image W has r radial pairs. If W
has an odd central digit, its source suffix has r pairs and no central
digit. Start at a state in F, read all r required output pairs through
(2), and apply the even-source closure to obtain the required central
digit. If W has even width, its source suffix has r-1 pairs and a
central digit. Read only the first r-1 output pairs through (2), and
use (4) for the last output pair. Treating that last pair as an ordinary
paired-column transition would give the wrong language.

Necessity follows by cutting the actual Q carry path after all stripped
S pairs. For positive W there are enough paired source columns for
this cut, and its state lies in F by (3). Conversely, every accepted
suffix starting in F can be preceded by a three-pair path from a Q
root, since every state in F belongs to A_3. Joining the carries and
using (4) constructs a complete literal Q addition. Any legal splitting
of the chosen source radial sums is valid, because Q depends only on
those sums and the central digit. The resulting output has radial
word S^3 W and width width(W)+6. Thus the source width is width(W)+5,
proving (1) for positive W.

The empty normalized word requires separate treatment: it has no
positive-width suffix to cut. The literal source `11111` has Q image
`111111`, whose three radial pairs all equal two. This proves (1) for
the empty word as well. There is no width-zero Q image, and the
preimage procedure rejects that impossible case when padding is zero.

To obtain a deterministic automaton, keep the subset of possible
carry states after ordinary output transitions. Also keep one Boolean
recording whether the most recently read symbol could have been the
odd-source center closure (4). This Boolean is the even-output terminal
label. Odd-output terminal labels are the digits k permitted by the
even-source closure. At the start, accept the empty word and forbid
an initial pair two. A separate initial-state flag enforces that last
restriction. Complete reachable subset construction yields 234 states
and 1638 labelled transitions, including the rejecting sink. No source
width or path-length cutoff enters this construction.

The code does not claim that 234 is the minimal number of states.
Minimization is unnecessary for the exact-language theorem.

## 4. Why three pairs are necessary

For W=(0,4,0,2) at even width eight, the complete closure-aware preimage
calculation yields no source for S^k W at k=0,1,2. At k=3 it yields a
source of width thirteen. One exact literal addition is

    Q(`0302002333130`) = `02103002010102`.

The output radial word is (2,2,2,0,4,0,2). The certificate stores the
source and its literal Q image; the validator independently reconstructs a source
backward from the center and replays the addition.

This is an exact impossibility check for each of the three smaller
padding counts: all possible input symbols, carries, and central
digits have been exhausted. It is not an unsuccessful bounded search
over source integers. The inclusions in (3) also explain why one
counterexample outside the A_2 language rules out both smaller bounds.
The bound concerns radial images; it does not promise that an
arbitrarily chosen literal splitting of S^3 W is itself a Q output.

## 5. A precise obstruction to the P-style prefix rank

Write T(C) for deleting exactly one initial radial two from Q^2(C),
when both maps exist and the result has no initial two. Then T has
the same retained width as C. Both rows below are exact maps, and
both sources are normalized Q images according to the exact language.

| Source pairs, even center | Target pairs after T | Width | First three pairs |
| --- | --- | ---: | --- |
| 1,4,1,4 | 1,4,0,2 | 8 | 141 -> 140 |
| 1,4,0,2,1 | 1,4,1,1,4 | 10 | 140 -> 141 |

The certificate includes the canonical literal source, both Q images,
and a source witnessing its normalized-image membership with three
padding pairs. The validator separately replays these additions. If a
potential depending only on the first three symbols strictly decreased
on every changed three-symbol prefix, these rows would require both
Phi(141)>Phi(140) and Phi(140)>Phi(141), a contradiction.

These are two different finite maps, not a two-cycle of full centers.
They do not contradict the proven period-two exclusion. They rule out
only a prefix-only potential applying to every such normalized-image
transition. A potential using deeper context, width, finite-state
annotations, or restrictions special to recurrent centers remains
possible. This distinction matters: a local projected cycle need not
have a compatible finite central closure over an entire temporal cycle.

Other exploratory routes did not yield a uniform-period theorem.
Ordinary lexicographic monotonicity already fails on the equal-width
map with radial source 142 and target 133 at width six. Restricting to
normalized images removes some local edges, but the two exact examples
above retain the bidirectional first-difference obstruction after the
common prefix 14. Larger fixed-period carry products and these local
rank failures are not used to infer any unproved general collapse.

## 6. Independent validation and reproduction

The producer uses the frozen quotient/remainder local implementation
and searches preimages forward from the Q roots. The independent
validator imports no producer arithmetic: it enumerates all inward
carry bits, reconstructs every automaton transition and center label,
checks reachability of all 234 states, and constructs preimages
backward from the center. Every accepted bounded witness is then
replayed with literal integer reversal and addition.

Complete controls cover all 30,812 radial descriptions of widths zero
through ten. Exactly 3,166 belong to the normalized-image language.
The recorded per-width digests include both acceptances and rejections.
These finite controls check the implementation; the saturation and
closure proof establishes the theorem at arbitrary finite width.

```sh
python3 scripts/certify_quaternary_normalized_images.py
python3 scripts/validate_quaternary_normalized_images.py
python3 -m unittest tests.test_quaternary_normalized_images -v
```

Files in this package are new. The 1,315 non-overview bindings of
`results/structure_checkpoint_verification.json`, pinned by SHA-256
`d00bbeb7ad1c6141a5f30bfbfe732e7a8e75446b03598ed45eff84874b951203`,
remain unchanged. This is a written mathematical proof with finite
independent carry checks, not a proof-assistant formalization.
