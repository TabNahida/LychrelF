# From 100 million additions to a certificate with 104 sums

**English** · [简体中文](decimal-chain.zh-CN.md) · [Topic index](topics.md)

Start with 196 in base ten and add its ordinary digit reversal repeatedly. At step **120,461,000** we can discard all but 104 sums of opposite digits. These sums alone rule out a palindrome for another **599 additions**, even if the entire middle is replaced. The argument for the last 21 steps uses [backward pruning](decimal-refine.md).

For the full orbit through **200,000,000 additions**, see the [later replay](decimal-checkpoint.md). It checks the complete 50-million-step overlap with the second certificate below. The shorter certificate here also covers changes to the middle at step 120,461,000.

## Which starting integers does this cover?

The following 104 symbols give the sums, starting with the two outermost digits. The letters `A` to `I` stand for 10 to 18. The line break has no mathematical meaning.

```text
CH16245I29CH36GI9I2HAC46EC91485DD3G9DHEE143968916879
I9169HGI864F5464AA25EF1B3971E7081FEIED0F465B84068C22
```

For every $r\ge0$ the number of starts of width $208+r$ with these sums is

```math
2^{63}3^{38}5^{26}7^{15}\,10^r.
```

A sum $q$ has $\min(q+1,19-q)$ ordered digit splits. The first sum is 12, so a leading zero is impossible. The second is odd, so none of the starts is itself a palindrome. The counts include the empty middle when $r=0$. No minimum depth or longest possible delay is claimed.

## How the 104 sums are linked to 196

| Additions from 196 | Digits | Pairs retained | What is retained |
|---:|---:|---:|---|
| 100,000,000 | 41,388,546 | 3,750,000 | [Opposite sums](../results/decimal_chain.xz) |
| 120,000,000 | 49,667,679 | 84,540 | [Two strings of digits](../results/decimal_continuation.xz) |
| 120,461,000 | 49,858,551 | 104 | [The sums above](../results/decimal_continuation.json) |

The [100-million-step computation](decimal-100m.md) gives a specific integer. Start with its outer 3,750,000 sums and make a short reference by splitting every sum as $\min(q,9)$ on the left and $q-\min(q,9)$ on the right. At every addition the [two-carry check](decimal-guard.md) tracks a common prefix of sums and a set of possible tails. If more than 6,144 distinct tails occur, it shortens **all** of them until they fit. Thus the true tail remains represented. The first unequal digit pair must be inside the common part.

After each 100,000 additions, join the two known ends of the reference to make a new reference. Resetting the uncertain part to an arbitrary middle discards information safely. The width of the reference changes at a restart. The actual width is the original width plus the accumulated growth bits. The [200 segments](../results/decimal_chain.json) cover 20,000,000 steps and 8,279,133 gains. Their first 733,730 gains and first mismatches agree step by step with the older replay. The longest agreement is 43 pairs, only at step 105,958,266.

The 84,540 surviving pairs suffice for another 461,000 steps in one piece. There are 190,872 more gains. At this point all 104 displayed sums are still forced, so even the arbitrary-middle version applies.

This also gives a larger family at **time 100,000,000**. With the archived sums, each length $7500000+r$ has

```math
2^{2968780}3^{1465979}5^{746074}7^{362703}\,10^r
```

starts avoiding a palindrome for 20,461,599 further steps. The first two sums are 18 and 17. This family is specified at a later time than the [earlier family](decimal-reach.md) of $56\cdot10^r$ inputs. The latter has a separate guarantee through step 100,733,743.

## The first 578 steps from the short certificate

Try both high carries at every retained sum word. Form the two streams of output digits, record any complete agreement of their visible parts and add the streams to form the next word. Merge equal words, retaining the minimum and maximum cumulative growth for each. If the set would exceed 262,144 words, shorten every word by the same amount and merge again. This can introduce impossible paths. It preserves every actual path.

[Two implementations](../scripts/decimal_continuation.py) check 111,014,208 transitions, with [C++](../scripts/decimal_tail.cpp) adding digits and Python adding whole integers. No visible alignment occurs for 578 steps. At the next step 22 candidate inputs pass the test. Their first 13 sums are `6833895456369`. The [refined test](decimal-refine.md) eliminates all of them.

Even the width becomes temporarily ambiguous. The first uncertainty is at step 120,461,550. At 120,461,578 the possible widths for 196 are 49,858,791 and 49,858,792. All continuations give **49,858,792** one step later.

## Consequences at later times

Let $V=120461578$. For the 196 orbit let $H(t)$ count palindromes at steps 1 through $t$ and $g(t)$ count gains since the start. At $V$, the maximum of twice the gains since 120,461,000 plus the [joint price](decimal-trade.md) is 484. The largest [frequency price](decimal-frequency.md) is 44. Substitution in the two bounds gives

```math
H(t)+2g(t)\le t-20743998\quad(t\ge V),
\qquad
254H(t)\le\max(0,23(t-V)+1034)\quad(t\ge0).
```

These bounds allow future palindromes. The exclusion interval itself is finite.

## A second certificate reaches 150 million additions

Return to the integer at step 100,000,000. Append the [next 5,500,000 sums](../results/decimal_chain_extra.xz) to the original 3,750,000. The first two sums are still 18 and 17. For every $r\ge0$ this specifies exactly

```math
2^{7319650}3^{3617212}5^{1840122}7^{895027}\,10^r
```

starts of length $18500000+r$. All are nonpalindromes, and they avoid palindromes for **50,000,000 more steps**. The [500 segments](../results/decimal_chain_150m.json) leave 88,240 known pairs. They use the same restart rule and the same cap on tails. The tests include 90,194,579,907 tail states before the two carry choices.

The two computations agree on every growth bit and first mismatch through step 120,461,000 and on the 84,540 retained pairs at step 120,000,000. The longer certificate fixes the width of the 196 orbit at step 120,461,578 as **49,858,792**. By step 150,000,000 the width has grown by 20,697,829 digits since the restart to **62,086,375**. Within these 50 million additions, the longest initial agreement is still 43 pairs, attained only at step 105,958,266.

With the same notation as above, take $U=150000000$. The endpoint prices are 0 for the joint bound and 33 for frequency. Hence

```math
H(t)+2g(t)\le t-25827256\quad(t\ge U),
\qquad
254H(t)\le\max(0,23(t-U)+781)\quad(t\ge0).
```

## Reproduction

[The generator](../scripts/decimal_chain.cpp) works with opposite sums. The full-digit replay checks every cut and the entire transcript. The [tail auditor](../scripts/audit_decimal_guard.cpp) then checks the common prefix against both possible carries. With `--tiles 4` the two engines work on overlapping strips with their own checks on carries entering each strip. The [digit replay](../scripts/audit_decimal_chain.cpp) uses a different strip size and batch length. Omit the option to use sequential digit addition.

```sh
xmake -b decimal_chain
xmake -b audit_decimal_chain
xmake -b decimal_orbit
xmake -b audit_decimal_guard
xmake -b decimal_tail
xmake -b reduce_decimal_density
python3 -m unittest tests.test_decimal_chain
python3 -I -B scripts/decimal_chain.py
python3 -I -B scripts/decimal_chain.py --generate build/chain120 --jobs 1 --tiles 4
python3 -I -B scripts/decimal_chain.py --verify build/chain120 --jobs 2
python3 -I -B scripts/decimal_continuation.py --chain build/chain120 --verify
python3 -I -B scripts/decimal_chain.py --wide
python3 -I -B scripts/decimal_chain.py --wide --generate build/chain150 --jobs 1 --tiles 4
python3 -I -B scripts/decimal_chain.py --wide --verify build/chain150 --jobs 2
```

Use a fresh directory for generation. The archived sums suffice for a full replay of the family. To check the link to 196 independently, also give [the script](../scripts/decimal_chain.py) `--endpoint FILE`, with the exact 41,388,546-digit integer from the earlier computation on a single line. It checks the length, SHA-256 and every archived sum. Full trajectories and large temporary files are only needed locally.
