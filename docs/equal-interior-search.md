# Equal nonextreme growing digits: exact periods and a bounded search

**English** · [简体中文](equal-interior-search.zh-CN.md) · [Topic index](topics.md)

The two-front argument in [two-front dynamics](two-front-dynamics.md)
leaves a separate possibility: both growing interiors can have the same
digit, strictly between zero and the maximum digit. This note derives an
exact modular filter for that possibility and searches short one-run and
two-run templates. No new cycle was certified among 159,792 starting
templates; the known positive control was recovered correctly. The complete
finite search evidence is saved in
[`equal_interior_probe.json`](../results/equal_interior_probe.json).

The search is restricted to specified word lengths, alphabets, parameter
origins, and a 24-step bound. It is not a classification of all equal-interior
families. All words are most significant digit first, and powers on words
mean repetition. No claim of mathematical novelty is made.

## 1. The exact minimum bulk period

Let the base be $b\ge3$, write $n=b-1$, and let the common interior digit
be $`d\in\{1,\ldots,b-2\}`$. Away from a bounded number of end positions,
each digit is added to another copy of $d$. The carry recurrence is

```math
c_{i+1}=\left\lfloor\frac{2d+c_i}{b}\right\rfloor,
\qquad e_i=2d+c_i-bc_{i+1}.
```

If $2d\le b-2$, the carry becomes zero after at most one position and
the interior output digit is $2d$. If $2d\ge b$, the carry becomes one
after at most one position and the output digit is $2d-(b-1)$.
The exceptional equality $2d=b-1$ has carry propagation and can produce
zero or $b-1$ interiors.

For a cycle that stays within equal, nonextreme interiors, the exceptional
case is excluded. Its bulk digits therefore obey

```math
d_j\equiv 2^j d\pmod n.
```

Put

```math
g=\gcd(d,n),\qquad M=\frac ng.
```

A return after $p$ steps is possible precisely at the level of bulk digits
when

```math
(2^p-1)d\equiv0\pmod n
\quad\Longleftrightarrow\quad M\mid 2^p-1. \qquad\text{(1)}
```

Thus $M$ must be odd. Conversely, if $M$ is odd, multiplication by two is
invertible modulo $M$, and its exact multiplicative order exists:

```math
\boxed{p_{\mathrm{bulk}}=\mathrm{ord}_M(2).} \qquad\text{(2)}
```

Every period of a full template cycle must be a multiple of (2). Its
finite ends, core, carries, and run-length increments still have to close;
(2) supplies none of those additional obligations.

There is no hidden boundary problem in the converse. A cyclic nonzero
bulk orbit cannot reach residue zero: that would require the odd integer
$`M>1`$ to divide a power of two. Nor can it reach the exceptional digit
$(b-1)/2$, since its next residue would be zero. Therefore the modular
orbit consists entirely of valid nonextreme digits and agrees with the
interior carry rule at every phase.

### Powers of two in b-1 and the number of available digits

Write $b-1=2^h t$ with $t$ odd. The condition that $M$ be odd is equivalent
to $2^h\mid d$. There are exactly $t-1$ admissible nonextreme starting
digits for a closed bulk cycle.

In particular, bases $b=2^h+1$ admit **no closed cycle consisting entirely
of equal nonextreme growing interiors**. This excludes the proposed
mechanism in bases 3, 5, and 9 in the present range. It says nothing about
different-interior families, other repeating words, or general Lychrel
numbers in those bases. A starting template outside a recurrent bulk cycle
can also have a transient into a different kind of family.

### Exact transient behavior of the bulk residue

For a noncyclic starting digit, write its reduced modulus as
$M=2^a r$, with $r$ odd. Repeated doubling removes exactly one remaining
factor of two from this reduced modulus at each step. After exactly $a$
doublings, the residue either reaches zero when $r=1$, or enters a nonzero
cycle of period $\mathrm{ord}_r(2)$ when $`r>1`$.

When $r=1$, the immediately preceding bulk digit is $(b-1)/2$; that is
the carry-propagation boundary, not a claim that the actual numeral becomes
zero. At that point the simple nonextreme-digit dynamics ceases to apply.
When $`r>1`$, the transient can lead to a valid nonextreme bulk cycle, but
the present search deliberately starts at cyclic bulk digits only. This
restriction can miss a short transient template whose eventual phase has
longer fixed words.

## 2. Application to one growing run

The same argument applies to a word

```math
U\,d^k\,Z
```

with fixed finite words $U,Z$. As $k$ increases, all but a bounded number
of positions in the growing run reflect into that same run. The interior
pair sum is again $2d$, and equations (1)–(2) follow unchanged.

For two runs, the corresponding template is

```math
U\,d^k\,V\,d^k\,Z.
```

Its two reflected growing intervals may have fixed offsets, but arbitrarily
long paired interiors remain after removing a bounded number of positions
from their ends. The same carry argument therefore applies.

If a closed one-run family returns with $k\mapsto k+s$, its total length
increases by $s$. A two-run family with the same update increases by $2s$.
Since one reverse-and-add operation increases digit length by at most one,
these give the further necessary bounds $p\ge s$ and $p\ge2s$, respectively.
They do not by themselves prevent a cycle.

## 3. A positive control outside the max/zero two-run class

The published base-four Seal family has one growing run of the interior
digit 2. Its source word is

```text
103320200023 2^(2+m) 302333113230
```

The displayed fixed words each have length twelve, so the parameter-zero
word has 26 digits. Its two fixed ends meet the growing 2-run with digit 3
on both sides, so its canonical run boundaries are unambiguous. The exact
canonical template in the stored reference is used by the script.

The control replaces the original run growth of three per cycle by a
trial input slope of one per free parameter. The exact explorer recovers
period six and parameter shift three. Rescaling the returned cycle slopes
by three yields an exact alignment with the stored known family. The
certificate and alignment are included in the output artifact, separately
from search hits.

This verifies that the search engine can recognize a valid single-run
mechanism with nonextreme digits. In base four, $M=3$ and the bulk period
is two; the full period six is a multiple of two, as required.

## 4. Exact finite search space

For each base 3 through 16, the search takes every nonextreme digit on a
closed bulk cycle with minimum bulk period at most 24. In this range the
largest such period is twelve. Two classes are enumerated:

1. **One run:** $U d^k Z$, where each fixed end is empty or has width one
   or two. Its alphabet is the set $`\{0,1,b-1,d,b-1-d\}`$. A nonempty $U$
   starts nonzero and ends in a digit other than $d$; a nonempty $Z$ starts
   with a digit other than $d$. Empty $U$ is valid because $`d>0`$.
2. **Two runs:** $u d^k v d^k z$, where $u$ is any single nonzero digit,
   $z$ is any single digit, and $v$ is any single digit other than $d$.
   The exclusion $v\ne d$ keeps two separate growing runs. Either outer
   digit may equal $d$; its adjacent run is then merged canonically.

The first parameter domain is $k=8+m$, $m\ge0$. Each candidate receives
at most 24 proposed symbolic transitions. A proposal from three sampled
parameters is accepted only after exact rational polynomial comparison,
and every reached phase must pass the universal nonpalindrome check.

If run-shape or affine-growth fitting fails, or if a nonidentical phase
has a particular future palindrome parameter, the search retries once at
$k=32+m$. Identically palindromic families receive no retry, since shifting
the parameter origin cannot remove an identity. No bound is repeatedly
increased along an infinite path. Each accepted claim, if any, would use
one fixed domain and a verified recurrence.

The exact candidate counts, before retries, are:

| Base | One-run templates | Two-run templates | Total |
| --- | ---: | ---: | ---: |
| 3 | 0 | 0 | 0 |
| 4 | 384 | 72 | 456 |
| 5 | 0 | 0 | 0 |
| 6 | 1384 | 600 | 1984 |
| 7 | 1000 | 504 | 1504 |
| 8 | 2384 | 2352 | 4736 |
| 9 | 0 | 0 | 0 |
| 10 | 3384 | 6480 | 9864 |
| 11 | 2000 | 4400 | 6400 |
| 12 | 4384 | 14520 | 18904 |
| 13 | 1000 | 3744 | 4744 |
| 14 | 5384 | 28392 | 33776 |
| 15 | 3000 | 17640 | 20640 |
| 16 | 6384 | 50400 | 56784 |
| **Total** | **30688** | **129104** | **159792** |

The widths of the positive control's fixed ends lie outside this short-word
enumeration. Its recovery is a separate correctness control and does not
inflate the candidate or hit counts.

## 5. Results and their exact scope

The completed run made 225,017 symbolic attempts: 159,792 first-origin
attempts and 65,225 fixed higher-origin retries. It took approximately eight
minutes of elapsed wall time on the available CPU. No new growing cycle was
certified. The outcomes after the optional retry were:

| Base | Templates | Retried at k >= 32 | Reached a universally palindromic phase | Unclosed after 24 verified edges |
| --- | ---: | ---: | ---: | ---: |
| 3 | 0 | 0 | 0 | 0 |
| 4 | 456 | 191 | 268 | 188 |
| 5 | 0 | 0 | 0 | 0 |
| 6 | 1984 | 739 | 1265 | 719 |
| 7 | 1504 | 622 | 928 | 576 |
| 8 | 4736 | 1860 | 2905 | 1831 |
| 9 | 0 | 0 | 0 | 0 |
| 10 | 9864 | 3936 | 5990 | 3874 |
| 11 | 6400 | 2167 | 4272 | 2128 |
| 12 | 18904 | 7842 | 11163 | 7741 |
| 13 | 4744 | 2073 | 2699 | 2045 |
| 14 | 33776 | 14087 | 19870 | 13906 |
| 15 | 20640 | 7945 | 12663 | 7977 |
| 16 | 56784 | 23763 | 33238 | 23546 |
| **Total** | **159792** | **65225** | **95261** | **64531** |

Every final palindrome witness in this run is an identity for every parameter
in that attempt's stated domain, rather than one isolated parameter root.
The exact preceding symbolic edges therefore show that the entire attempted
domain reaches a palindrome at that recorded phase. This is a genuine
obstruction for those specific templates and domains. It does not exclude
smaller parameter values omitted when the origin was raised.

The remaining 64,531 templates have 24 valid universal edges but no growing
recurrence within the bound. Most (64,360) of these came from the higher-origin
retry; the other 171 already reached the limit at the first origin. This
large unresolved set means the experiment supplies substantial short-path
evidence but cannot support a broad nonexistence claim.

For example, the decimal template

```math
8\,1^{32+m}\,9
```

has 24 certified nonpalindromic symbolic transitions in the saved trace.
It has no recorded recurrence certificate. The finite trace must not be
reported as a decimal Lychrel construction. Increasing the minimum run
length to keep extending a path would likewise not establish an infinite
claim for any one fixed starting integer.

## 6. Reproduction and interpretation

Run from the repository root:

```bash
python3 scripts/probe_equal_interiors.py
```

The artifact preserves the exact bulk periods, counts by search class and
failure reason, counts at each origin, deepest unclosed symbolic traces,
representative failed proof obligations, and any completed certificates.
An unclosed trace proves only its listed finite number of universal edges.
It does not prove that every member of the starting template avoids
palindromes forever.

A failed universal nonpalindrome check means that the proposed domain
contains a palindrome at that phase. Unless the witness states that the
phase is identically palindromic, it does not refute all parameter values
or the parameter-zero seed individually. A step-limit outcome means only
that the restricted explorer did not find a certifiable growing recurrence
within the stated bound.

The finite search does not cover longer fixed ends, larger cores, other
parameter origins, noncyclic starting digits, unequal growth slopes,
three or more growing runs, or longer repeating blocks. The exact modular
classification helps allocate future searches, but closure of the fixed
digit structures remains the central missing proof obligation.
