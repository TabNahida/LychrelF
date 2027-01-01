# Beyond individual Lychrel numbers

**English** · [简体中文](related-research.zh-CN.md) · [LychrelF](../README.md) · [Proof guide](results.md) · [Topic index](topics.md)

Two starts can merge after one addition. Two other starts can agree on
every palindrome test for 53 steps while their values stay far apart.
What can we infer from each kind of agreement?

We use $T_b(n)=n+R_b(n)$, where $R_b$ reverses the digits in base $b$
without padding. We keep adding after a palindrome. Step 0 is the input, and step 1
is the first sum. The [verification guide](verified/README.md) distinguishes
Lean proofs, mathematical arguments and independently checked computations.

## 1. How many paths stay separate forever?

In decimal, `56` and `65` both lead to `121`. In general two paths meet
if they reach the same integer, even at **different** steps. Counting
starts can therefore overstate the number of separate trajectories.

The [base-six construction](base6-orbits.md) encodes a word in pairs
of digit blocks. Its three letters contribute 1, 3 or 4 pairs. To count
words occupying $k$ pairs, group them by the last letter. This gives

```math
V_0=1,\qquad V_k=V_{k-1}+V_{k-3}+V_{k-4}\quad(k>0),
```

with negative indices set to zero. The crucial step is a proof of when
two codes can merge. After choosing representatives, the construction
gives $V_{n+1}+V_n$ pairwise disjoint Lychrel trajectories with starts
of exactly $112+2n$ digits. For $n=44$, the two counts are 1,328,767,776
and 821,223,649. Thus **at least 2,149,991,425 trajectories** have a
200-digit representative in base six.

[Lean counting proof](../formal/OrbitCounts.lean) · [Counts in bases three and six](formal-suite.md#certified-counts-at-the-same-length) · [More families from closed walks](paired-orbits.md)

**A second count.** In [base 802](return-codes.md) the ends cost 428 digits
and each bit costs 16. At width 1,000 there is room for at most 35 bits.
Counting from the empty word gives $2^{36}-1$ messages. Pad each with
copies of the middle digit. One cycle gains two digits. Starting before
the first gain or after it, with the padding adjusted to fit, realizes
both parities for the original central length. This gives **137,438,953,470
disjoint trajectories**. The same codes yield an identity submatrix of
order $2^{36}-1$ for the finite return test.

**Why counting starts is different.** In [base five](quinary-orbits.md)
a code in the middle can survive indefinitely. At 3,000 digits a single
choice of center already gives 100,017,707,001,094 disjoint trajectories.
By contrast, [splitting each opposite sum](paired-preimages.md) produces
many starting values that merge after just one addition. Both results are
lower bounds, on different sets. The [switch construction](switch-codes.md)
also works in every power-of-two base. A [different construction in
base nine](nine-word.md) counts paths by a rational generating function.

**What changes if the middle repeats a word?** In [base 197](triple-197.md)
a repeating triple gives 416,021 disjoint trajectories at 3,000 digits.
These also stay separate from all 3,016,407 paths counted by the
[constant-run language](base197-one-run.md). For a single nonconstant
growing word the [shortest return](six-returns.md) takes six additions.
The [interior carry calculation](triple-spectrum.md) allows exactly
$6/49$ of bases in the alternating six-step case. For [four digits and eight alternating steps](quad-spectrum.md) the fraction is $205142/845325$. In both tests the decimal interior passes and the required finite ends fail.

## 2. Which starts merge into a given target?

In base four, the 23-digit number `11321111123121220023201` has exactly 48 positive-time ancestors. Every one reaches it in one step, has no predecessor and never encounters a palindrome. The [formula for powers of two](power-roots.md) covers all lengths from 23 for bases at least four. In [nine specific bases](root-images.md) the number of such targets and the number of ancestors both grow at least exponentially in the input length. Different first images may still merge later.

Take the seven-digit target $`A_b=[1,0,b-1,b-2,b-1,0,0]_b`$ and count
every positive integer that reaches it, including the target itself.
The [complete inverse classification](results.md#the-full-inverse-orbit-of-a-seven-digit-target)
detects two different arithmetic properties of the base.

- Three- or four-digit predecessors exist exactly for [Mersenne bases](mersenne-ancestors.md) $b=2^k-1$, $k\ge2$.
- Every member avoids palindromes forever **including step 0** exactly when $b$ is a power of two. [Starting at step 1](entrance-times.md#universal-criteria) changes the criterion. The base must be even and the target must itself avoid palindromes forever. These two conditions together suffice.

In decimal there are exactly **921** starts. Each first produces a
palindrome ten steps after reaching 1,098,900.

| First positive step with a palindrome | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|
| Number of starts | 1 | 810 | 90 | 20 |

Only `27972` moves to step 0 under the strict convention. It reaches the
target in three additions and next becomes palindromic at `4964444694`.
The [counting formula across bases](verified/appendix-conventions/README.md)
measures how often the two tests differ on the way **to** the target.

For one [87,254-digit decimal target](decimal-history.md), prescribe the ends of the integer three steps before arrival. Only four of the 3,946 choices have a parent, and the longest path has four steps. With no restriction on the ends, the exact maximum is eleven. A longer path would require incompatible changes of width at the outside and the center.

## 3. Can a five-digit start reproduce a record at every large width?

Starting with `10000`, the first 53 decimal additions give palindromes at
steps **1, 2, 3, 4, 6, 9, 10, 11, 12, 16, 18, 53**. This attains the
[twelfth record](verified/appendix-exact/README.md) even though another
start reaches the sixth palindrome at step 8.

The [finite replication theorem](verified/appendix-lift/README.md)
works in every base. If $n$ has $w$ digits and grows to at most $k$
digits by a chosen step $T$, use

```math
y=(1+b^{W-w})n,\qquad W\ge w+k.
```

Through step $T$ the copies remain far enough apart to add independently.
At every step, including step 0, the new value is palindromic exactly
when the old one is. For `10000` the value at step 53 has 26 digits.
Hence **every width from 31 onward** reproduces the pattern. The
[construction with more copies](verified/appendix-lift/TileExamples.lean)
gives at least $2^m$ distinct starts
at every width $W\ge54m+31$ for each integer $m\ge0$. The required
spacing depends on the chosen horizon, so this argument alone cannot
certify infinite avoidance.

We can also count distinct patterns of visits. The [first 19 steps](decimal-language.md) admit 9,360 patterns. Exactly one has eleven palindromes, and `10000` realizes it.

## 4. What is known for all future steps of 196?

**What the outer digits can prove.** If the first three sums are $7,18,7$, every middle avoids a palindrome for nine steps. The decimal integer `196196` shows that nine is optimal. [A table for the first four pairs](decimal-delay.md) gives the exact answer for every choice of sums. It also shows why choosing an independent carry at each step can give the wrong answer even with arbitrarily many extra pairs.

[With five pairs](decimal-quints.md) the maximum rises from 22 to **30**. There are 99,451 inputs where the free carry model predicts a hit too early. The greatest discrepancy is 22 additions.

[Six pairs](decimal-six.md) raise the maximum to 39. For [seven pairs](decimal-seven-pairs.md) it is 47. Of the 846,825,858 sum strings, only ten attain 47. Each still does so at [every width from 61 onward](decimal-separated.md). When the specified digits are two copies of 196, [24 zeros on each side of the middle](decimal-padded.md) protect the first 139 additions for every middle. With 23 zeros on each side, step 105 is possible.

Write $H(n,t)$ for the number of palindromes among the first $t$ decimal
outputs and $g$ for the increase in digit count over the same steps.

| Scope | Bound | What it tells us |
|---|---|---|
| Every positive decimal input | $254H(n,t)\le23t+2380$ | The long-run upper density is at most $23/254$. At $n=10000$ and $t=18$ there are 11 hits, so 2380 cannot be lowered. |
| The orbit of 196, $t\ge0$ | $254H(196,t)\le\max(0,23(t-200000000)+758)$ | The [first 200,000,000 additions](decimal-checkpoint.md) avoid palindromes. The endpoint has frequency price 32. |
| The orbit of 196, $t\ge0$ | $2g>t$ exactly at $t=9$ | A future palindrome requires $2g<t$ at that step. This is a necessary condition. |

The [frequency proof](decimal-frequency.md) and
[growth proof](verified/appendix-orbit/README.md#the-196-orbit) extend
finite initial calculations by induction. Whether 196 ever reaches a
palindrome and whether any orbit attains limiting density $23/254$ remain open.

A [separate certificate for the thirteenth visit](decimal-window.md) limits
every 105 consecutive outputs to 12 palindromes. Substituting $t=105$ in
the uniform frequency bound alone gives 18. Different arguments give
the stronger bounds at short and long time scales.

**Special inputs and typical inputs.** Start from $D$ decimal nines with
$D\ge4$. If a palindrome ever recurs, it takes [at least](maximal-repdigits.md) $2D+10000$ additions. For a uniformly random $D$-digit decimal integer, the probability of a palindrome by $4\log_{10}D$ steps [tends to zero](decimal-samples.md). The proof joins short intervals across random gaps. Using a single long run of nines gave an [earlier coefficient of eleven sixths](decimal-typical.md). The [general bound](typical-delay.md) applies to every base.
Neither statement decides whether 196 ever reaches a palindrome.

**If many starts meet, how many have no predecessor?** The [Pell recurrence](decimal-pell.md) counts every third preimage of a target formed by two copies of 7436. For the [nine-step construction](decimal-nine.md) at width 1,000, at least $2.6\times10^{607}$ starts without predecessors reach the prescribed term and avoid earlier palindromes. The [cubic estimate](decimal-moment.md) applies when the family is selected by its future. There is an [exact threshold](decimal-threshold.md) for guaranteeing that the fraction with a predecessor tends to zero uniformly. For a single target, the [Fibonacci bound](decimal-proportion.md) also allows both possible parent widths.

**Can local records give an infinite orbit?** For a different [110,298-digit start](decimal-seam53.md), keep the true initial row and prescribe a 53-step cycle for the outer 55,143 pair sums. Checking six more columns allows a misaligned cut on every row forever. A seventh column is impossible. The true orbit leaves the prescribed sums at step 32.

The [extension criterion](decimal-extension.md) increases time and depth together. To test $T$ additions, write the $w$ pair sums of a true start and pad them with $T$ zeros. If arbitrarily long tests succeed with a misaligned cut on every row and a uniform bound on $w$, some decimal start avoids every positive-time palindrome. For the specified growth pattern, the [945-step exclusion](decimal-exclusion.md) even lets us omit the marks and obtain the conclusion on a tail. A bounded-start construction is still missing.

## 5. Why does reading the digits from both ends help?

The [one-step palindrome test](verified/appendix-hit/README.md) uses
sums of opposite digits. The project formalizes Ando's criterion for
$b\ge3$ and gives a separate test for binary. The same pairing also
matters for arithmetic tensor geometry (ATG).

Record a yes or no for each possible digit string. Split its digits
into row indices and column indices and compute the rank of the resulting
zero-one matrix. The entries encode the same test in both orders.

| Test | Usual order, middle cut | Grouping opposite digits |
|---|---:|---:|
| [Five-digit predecessors](entrance-tensor.md) of $A_b$ in base 32, with the middle digit fixed | 992 | 5 |
| [Six-digit predecessors](six-cuts.md) of $A_b$ in base 32 | 30,752 | 31 at the best balanced cut |
| [Twelfth decimal record](verified/appendix-paired/README.md), 256 digits, counting from step 1 | 120,828 | At most 28 at **every** cut |

The last bound holds at every input width, while the usual middle rank
grows exponentially with width. Even approximation preserves a separation
for five-digit predecessors. At relative Frobenius error at most $1/2$,
the natural order in base 32 needs real rank at least 512 and the paired
order needs just 1. These are ranks of specified matrices. They do not
give a general running-time bound for Lychrel searches.

**How does ATG connect to synthetic arithmetic cohomology (SAC)?** Group the additions into blocks of 53. For $n$ blocks, [Lean verifies](decimal-synthetic.md) that the two end conditions on the carry equations give primitive quotients of orders $A^n-B^n$ and $A^n+B^n$, where $A=2^{11}11^{21}$ and $B=5^{21}$. Assume the ATG Gaussian cut formula, the SAC II length theorem and the corresponding integral and logarithm laws. In natural units per block the two cut values approach the same length $\log A$ from opposite sides, with gap below $(\log 2)/n$. These values compare quotient labels. To realize a record on one integer we must still check its digits and carries.

**A fixed target.** At 1,595 digits, testing whether a base-five input
has the [same first image as the short seed](quinary-fibers.md) gives a
matrix of rank $2^{525}3^{205}5^{153}$ at the ordinary middle cut.
Putting opposite positions together gives a sharp maximum of five.
The [palindromic examples](quinary-palindromes.md) also yield an
identity submatrix for the difference of the two Lychrel indicators.

**A longer time limit.** Take a 1,000-digit decimal input and ask if any
of its first 176 additions produces a palindrome. A deterministic algorithm
reading once from the high end needs [at least 1,326 bits](guarded-comparison.md)
at the midpoint. Two equal-size parts of the input encode a comparison.
Their possible values give a triangular submatrix with $10^{399}$ rows and ones on the diagonal.

**What if we iterate forever?** In base three encode two sets of $m$
bits each at opposite ends of an $82+14m$ digit integer. All $4^m$
starts merge at step 10. Exactly $3^m$ of them visit a palindrome once,
at step 1. The rest avoid palindromes forever. The [intersection construction](lychrel-intersection.md)
gives a submatrix of rank exactly $2^m-1$ under either Lychrel convention.
A singleton suffix recovers any chosen bit of the prefix. A deterministic
single pass from the high end must therefore distinguish at least $2^m$
states. This also works in bases [5](quinary-palindromes.md), 6, 9, 11, 13 and every power-of-two base.
Whether pairing keeps the rank bounded for the full infinite-time test
remains open.

## 6. Which growth patterns can be ruled out?

**Ordinary orbits.** In bases 25 and 26 the [lower limit of the average
digit gain per step](dyadic-growth.md) is at least $2/9$ for every
positive start. In binary, write a 1 when a step adds a digit and a 0
otherwise. If that sequence eventually repeats with least period at most
18, [it must alternate](binary-periodic-overflow-schedules.md). The digits
themselves need not be periodic.

**One growing run.** Suppose a pattern of finite ends repeats after $p$
steps, with a run of identical digits between them growing by $g$ places.
The digit may change between phases. In decimal, the [strict growth theorem](verified/appendix-strict/README.md)
and the [orbit bound](verified/appendix-orbit/README.md), both proved in Lean, give $2g\le p<4g$.
[Computer-assisted exclusions](verified/appendix-frontier/README.md)
further require $p\ge52$ in decimal and $p\ge56$ in base six. Whether
those endpoints can be attained is a separate question.

The same model with $g=1$ and period three occurs in [148 bases up to
one billion](lifted-one-overflow.md). For **each fixed period**, the
[proportion of bases](one-overflow-density.md) admitting a return with
$g=1$ tends to zero. This leaves open whether there are infinitely many
such bases and how often other constructions work.

In the same range, [only three bases](return-minima.md) work in nine
steps with $g=1$. Allowing all growth rates drops the least base for a
nine-step return to 3921 by repeating a three-step return three times.
This distinction matters when counting primitive periods.

**Unequal lengths.** With two growing words, a longer nonconstant word needs a least period sharing a factor greater than one with the length of the shorter word. The [overlap proof](coprime-overlap.md) applies in every base. In particular it excludes a single digit facing a nonconstant triple even when the fixed pieces and the number of steps are unbounded.

**Allowing several growing words.** The [minimum return periods](word-exterior.md)
in bases three, five, six and nine are 20, 22, 12 and 10 respectively.
In [decimal](decimal-ends.md), two ends of 435 digits can agree again
after 8, 11, 12, 16, 22, 24, 32 or 33 steps among the first 33.
None of those eight cases closes into a growing return. This distinguishes
a long match from an identity that holds for all sufficiently large widths.
At step 34 a [42,340-digit input](../results/decimal_21144.txt) repeats 21,144 digits on each side. For [the first 47 steps](decimal-depth.md), only multiples of 8, 11 or 12 allow deeper matches.

An early [53-step return](decimal-53.md) matched 21,276 digits on each side. The [110,299-digit example](decimal-53-record.md) increases this to 55,143. Comparing only the first and last 10,000 digits every 53 steps gives 4,785 consecutive returns. Matching the full prescribed profile of 55,143 pairs at every step from the original phase lasts at most 130 additions.

How little of such an orbit identifies its growth pattern? If at least 2,655 sums return within 53 steps, [one reading of four sums](decimal-identify.md) suffices. Reading only the outermost sum can require 36 consecutive observations. Both bounds are sharp.

Can deeper and deeper matches occur far apart? If at least 71 pairs match at every comparison twelve steps apart, [all the depths are bounded](decimal-ceiling.md) on a single orbit. A sharp estimate for the underlying digit sums is attained by a 151-digit integer whose regular depth jumps from 71 to 76 in one step.

For the nine-pair type, the [sharp relation between the two extreme depths](decimal-peaks.md) separates sums from literal digits at three rounds. A 157-digit integer reaches the four-round bound with depths 78, 76, 73 and 73.

One can also minimize the largest middle left unchecked over the entire sequence. For [six rounds](decimal-caps.md) the answer is 24 digits. The least witness uses depths 71, 75, 75, 75, 75, 77. Even if only the sums must match, a maximum of 23 is impossible.

For a fixed comparison depth, [four returns](decimal-neutral.md) eleven steps apart require an initial middle of at least 25 digits once 58 pairs are watched. With twelve steps between comparisons and 71 pairs watched, the neutral type needs 19 digits. Both limits are attained for every greater depth as well.

At the same fixed depth, a [fifth neutral return](decimal-fifth.md) at spacing twelve requires a middle of 25 digits. Two different prefix depths give the same 591 profiles and the same count of 329,455,106,538 starts.

Adding a fifth eleven-step return costs at least five more digits. The [general bound](decimal-terminal.md) for $R\ge5$ is $r\ge4R+10$ at depths of at least 58. The method also bounds how often the inner sums can deviate from a particular eight-pair pattern.

Do the sums and the digits really give different problems? At 71 pairs, a [160-digit integer](decimal-fixed.md) achieves nine twelve-step returns for sums, while the shortest literal match takes 161 digits.

**A palindrome during a return.** Through 47 steps, [28 returning pair sums](decimal-palindrome.md) exclude even a single palindrome in that interval. With 27 pairs, all exceptions have their palindrome at step 27 and their match at step 40. A [variable-spacing construction](decimal-spacing.md) gives 84,814,248 distinct palindromes from 1,000-digit inputs alone.

**Repeated end matches.** In [base seven](seven-matches.md), 41 steps can
preserve 3,160 digits on each side. At 3,161 digits, only multiples of 2
or 3 work through step 42. For those multiples one can even prescribe
the number of [successive matches](end-recurrence.md) and fill the middle
arbitrarily behind fixed ends. Still [none of these periods](seven-returns.md)
allows every variable word to grow.

## 7. What did the carry calculations settle?

**Repeating one cycle.** In the [15-digit catalogue](complete-carry-pumping-catalogue.md),
each template fixes a path, an insertion point, one carry cycle and the
suffix. All **245,322** templates are classified for arbitrarily many
repetitions. In 369, the original base works at every count. In the other
244,953, only zero insertions work. None produces a different base.
Mixing cycles or changing the path falls outside this classification.

**An auxiliary system.** Keeping leading zeros changes reversal. For the
[retained-width map](odd-pulse-completion-research-continuation.md),
consider odd $b\ge51$ with $b+5$ divisible by 4 but not 8, admitting
a stationary pattern of opposite-digit sums. If that block ever appears
at the outer edge, it first appears within three applications of the
map, possibly at step 0. The [proof and independent checks](odd-pulse-completion-integration-audit.md)
also rule out compatible cycles that keep adding stationary blocks. This
restricts one mechanism in the auxiliary system. The ordinary integer
problem still requires a separate proof of palindrome avoidance.
