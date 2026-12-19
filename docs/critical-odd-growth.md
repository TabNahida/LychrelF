# Delayed stripping in eight further critical odd bases

## 1. Result and scope

For a retained-width word C=(c,n) in base b, let

    s=c+R_n(c),
    Q(c,n)=(s+R_n(s)+1,n+1), provided s<b^n.

Leading zeros are retained. Let S be the stationary radial root word
from the [odd auxiliary classification](auxiliary-stationary-rays.md),
and let L be its number of opposite digit pairs. The S-depth of a word
is the number of consecutive copies of S at the outside of its radial
pair sequence.

This note proves the following bound in each of eight specified critical
odd bases. For every initial retained width n, every defined iterate,
and every positive S-depth k,

    S-depth(Q^t(C))=k>=1  implies  n>=K+D(k-1),             (1)
    D=2L-R.

The constants are:

| Base b | Root length L | Maximum entry delay R | Minimum initial width K | Width decrease D |
| ---: | ---: | ---: | ---: | ---: |
| 51 | 36 | 6 | 71 | 66 |
| 65 | 68 | 2 | 136 | 134 |
| 75 | 52 | 2 | 104 | 102 |
| 113 | 58 | 2 | 116 | 114 |
| 141 | 136 | 2 | 272 | 270 |
| 147 | 42 | 2 | 84 | 82 |
| 173 | 88 | 2 | 176 | 174 |
| 185 | 84 | 2 | 168 | 166 |

Equivalently, the uniform depth bound is

    B_b(n)=max(0,1+floor((n-K)/D)).                         (2)

The bound includes t=0. It excludes every finite-center cycle of exact
stationary S growth returns, including cycles with different block
counts. Together with the frozen base-five result and the noncritical
odd-base theorem, it covers every odd base at most 201 whose stationary
Q root word exists. That last statement combines certified cases; it
does not extend (1) to all critical odd bases without a base bound.

Base 51 has a literal source at width 71 that reaches S, so the earlier
72-digits-per-block bound is false there. Section 7 supplies its exact
radial description and a six-map replay. No arbitrary-Q termination
claim or ordinary Lychrel existence claim is made. The remaining search
space includes nonstationary infinite Q dynamics and other growth
structures.

## 2. The necessary one-step prefix relation

The carry state is q=(a,d,e,f,p), with first-addition outside carries
(a,d), second-addition outside carries (e,f), and pending high output
digit p. For an input pair sum x and inward bits A,D,E,F, put

    u=x+a-bA,           v=x+D-bd,
    l=u+v+e-bE,         P=u+v+F-bf,
    y=l+p,             q'=(A,D,E,F,P).                    (3)

Require 0<=x<=2b-2 and 0<=u,v,l,P<b. The two Q roots are

    (0,0,1,0,0),        (0,0,1,1,1).

For length-L radial words, define U -> V if some root carry path in
(3) consumes U and emits V. Every actual Q step from a source of width
at least 2L induces such an edge on its first L pairs. Unfinished carry
paths need not have a compatible finite center, so this relation is a
necessary overapproximation of actual prefix dynamics.

For a language A, let Pre(A) be every input word emitting some member
of A under this relation. Define

    A_0={S},
    A_(j+1)=Pre(A_j) minus {S}.                           (4)

A word belongs to A_j precisely when a necessary path of j temporal
steps ends at S and every earlier vertex on that path differs from S.
The certificate proves, separately for each base,

    A_R is nonempty,  A_(R+1) is empty,
    S belongs to Pre(A_0),
    S does not belong to Pre(A_j),  1<=j<=R.              (5)

Let H be the union of A_0 through A_R. The checker also directly verifies
Pre(H)=H. Hence H is exactly the complete necessary backward basin of S.
The equalities are language equalities, not numerical stopping criteria.

## 3. Exact compression instead of word enumeration

A deterministic acyclic automaton represents each fixed-length language.
Node 0 is the empty language and node 1 contains the empty word. Every
other node stores distinct symbol/child pairs. Equal suffix transition
maps share a node. The resulting directed acyclic graph is an exact
representation of all accepted words, even when their number is huge.

To compute Pre(A), combine each output-language node with a carry state
from (3). For each output transition, enumerate every legal inverse
column edge, label it by its input symbol, and retain its new carry and
output-language node. Subset construction determinizes this complete
nondeterministic relation. After L columns every carry state is accepted,
as required by the necessary prefix relation. Canonical suffix sharing
then permits exact union, difference, and equality of languages.

For each nonterminal node v with edges x -> v_x,

    number_of_words(v)=sum_x number_of_words(v_x).        (6)

The huge counts below are exact integers obtained from (6):

| Base | Words in H | Nodes representing H |
| ---: | ---: | ---: |
| 51 | 74709077065728 | 973 |
| 65 | 259407338536540569600 | 77 |
| 75 | 13510798882111488 | 236 |
| 113 | 253327479039590400 | 67 |
| 141 | 76563532557211154279259286672147847577600 | 145 |
| 147 | 6322191859712 | 149 |
| 173 | 272008309413291564308889600 | 97 |
| 185 | 17000519338330722769305600 | 93 |

The complete package uses 4,800 saved nodes across all eight bases,
including the individual A_j languages and finite boundary languages.
It therefore avoids enumerating up to roughly 7.7 times 10^40 separate
prefix words. Compression does not truncate the carry choices or the
accepted language.

In base 51 the cardinalities of A_0 through A_7 are

    1, 26843545599, 113011326976, 1185410973696,
    1176821039104, 14190571945984, 58016418234368, 0.

In each of the other seven bases, A_2 is nonempty and A_3 is empty.
The certificate saves all language nodes and roots, so the terminal
empty language and every preceding equality in (4) can be rebuilt.

## 4. Temporal consequences at arbitrary widths

Suppose an actual trajectory starts at width n>=2L and later has an
S prefix. Its prefix path ending at that occurrence lies entirely in H.
If its first S entry occurs at time j, its initial prefix belongs to A_j.
Equation (5) therefore gives

    j<=R.                                                (7)

Once that path enters S, it cannot leave and recover. Otherwise its
first departure would give an edge S -> U for some U in A_i, i>=1,
contradicting S not in Pre(A_i). Leaving H would also prevent a return,
because Pre(H)=H. Thus every state from first entry through the target
occurrence retains S.

This argument bounds the first-entry delay even when a trajectory has
other possible carry continuations in the overapproximation. It needs
no assertion that all necessary edges are realizable.

## 5. Exact finite central closures and the width threshold

A full finite radial word consists of its outside pair sums, followed
by a middle digit when its width is odd. The same automaton representation
can encode languages of full finite radial words. The map Q depends only
on these radial data: changing the two digit splits of a fixed pair does
not change c+R_n(c), hence does not change the next state.

After all source pairs have been consumed, exact central closure replaces
the arbitrary final-carry acceptance used in Section 3.

For an even source width 2r, no source digit remains. The first and
second carry fronts must meet:

    a=d,  e=f.

The output has a single middle digit p. Therefore the remaining target
language must accept the one-letter word (p). This includes width zero;
its Q output is the one-digit retained word 1.

For an odd source width 2r+1, a source middle digit x remains. Its closure
is

    z=2x+a-bd,       l=2z+e-bf,
    0<=x,z,l<b,      final output pair sum=l+p.            (8)

The remaining target language must accept the one-letter word (l+p).
These equalities enforce both carry fronts and the middle output, so
they describe exact finite preimages, not necessary unfinished paths.
The producer uses divmod for (8); the independent checker uses the
subtracted carry equations as displayed.

At width 2L, H is a language of complete radial words, with no residual
center. Pull it back exactly through one Q map to width 2L-1. For bases
65,75,113,141,147,173,185 the result is empty. Therefore any trajectory
starting below 2L can never reach S: if it did, it would pass through a
width-2L word in H, which has no source at width 2L-1.

Base 51 is different. The width-71 preimage language has exactly
19,243,600,969,728 radial sources. Pulling this complete language back
to width 70 gives the empty language. Thus no initial source of width
at most 70 can ever reach S. This proves the K column of Section 1 for
all eight bases.

The formerly observed width-boundary closures in bases 75 and 147 used
the larger product language T. They do not contradict the empty exact
H boundary: a Q-image prefix in T need not lie in the actual necessary
backward basin of S. This is why retaining the complete prefix language,
instead of only independent symbol options, strengthens the result.

## 6. The all-width depth induction

First, every initial width n<K has depth zero at all defined times, by
Section 5. The only further case below 2L is base 51 at n=71. If such a
trajectory ever reaches S, look at its state of width 72. Section 4 gives
first S entry at most six maps after that state. The actual literal
center at entry consequently has width at most six, which is below K.

From that first entry until any later S occurrence, S persists. The
frozen exact two-branch stationary padding identity says:

* If the inner Q map is defined, stripping S from the outer output
  gives exactly that inner Q output.
* An inner first-addition overflow changes the final outside pair by
  one, so the outer output cannot still have prefix S.

Thus every center map during this persistent interval is defined and
is exactly Q. The center starting below K can never reach S by Section
5, so the outer trajectory has depth at most one. This handles n=71.
No termination claim for that center is needed.

Now use strong induction on the initial width n>=2L. For a defined
output with positive depth k, let j be its first S entry. By (7),
j<=R. Its residual literal center begins at width

    n'=n+j-2L <= n-(2L-R)=n-D < n.                       (9)

S remains present through the target output. By the padding identity,
stripping it transports this center by Q, and the final center has
depth k-1. The induction hypothesis and monotonicity of (2) give

    k-1 <= B_b(n') <= B_b(n-D).

For every n>=2L in the table,

    B_b(n)=1+B_b(n-D).                                  (10)

Hence k<=B_b(n), proving (1). If the initial word already begins S,
choose j=0; therefore t=0 is included. The proof uses actual retained
centers only after entry, so it does not require a preimage center to be
identified with an unshifted Q output.

Finally, an exact growth return

    Q^(2Lq)(C)=S^q[C'],  q>=1,

preserves the residual center width. A sequence of such returns lifts
through conditional padding to an actual trajectory with at least the
sum of its q values as S-depth. The fixed finite initial width and (1)
bound that sum. A directed cycle could be repeated to exceed the bound,
so every such finite-width cycle is excluded, including mixed q.

This argument does not show that every infinite trajectory accumulates
stationary S blocks. Arbitrary infinite Q dynamics remains outside its
scope.

## 7. Literal counterexample and unsuccessful approaches

In base 51, take retained width 71, middle digit 21, and the following
35 outside pair sums, listed from the outside inward:

    23,55,15,69,63,74,53,0,8,71,14,19,55,6,63,63,65,63,
    72,61,58,75,2,8,55,51,60,74,58,18,17,8,63,70,7.

This specifies an exact literal source by choosing low digit min(x,50)
and high digit x-min(x,50) for each pair sum x. Equivalently,

    c=21*51^35 + sum_(i=0)^34 [min(x_i,50)*51^i
                               +(x_i-min(x_i,50))*51^(70-i)].

Its first six Q maps are defined, at widths 72 through 77. The first
S prefix appears at the sixth output, at width 77, leaving a five-digit
center. The certificate saves every integer state and radial prefix,
and the checker replays all six maps with literal digit arrays. Since
71<2L=72, this is a genuine counterexample to the old depth bound, not
merely to immediate backward prefix persistence. It is consistent with
(1), which allows one block at initial width 71.

Directly extending base five's explicit word list was unsuitable:
the number of words in H is already 74,709,077,065,728 in base 51.
The successful replacement retains exact suffix-sharing automata.

Another exploratory shortcut was to try proving the small residual
centers terminate within 100 maps. That bound is false even for a
one-digit base-51 source: the retained state (8,1) performs exactly
216 successful Q maps and then fails. Its full stopping count and final
state are independently replayed in the certificate. The actual proof
uses the empty finite inverse boundary language, which excludes later
S entry without requiring rapid termination or any termination at all.
No bounded survival run is used as evidence of an infinite orbit.

A separate producer-only scout applied the same language construction to
all 37 critical odd bases from 7 through 1,001. Its non-two entry delays
were base 51 (L=36,R=6,K=71) and base 767 (L=66,R=3,K=131). Thus a
proposal that every larger critical base other than 51 has delay two
already fails at the level of the necessary prefix relation. These
additional bases have not undergone this package's independent checker;
they are a next-investigation lead, not an extension of the eight-base
theorem. The complete temporary scout is reproducible with:

```sh
python3 - <<'PYSCOUT'
import sys
from lychrelf.auxiliary_stationary_rays import positive_odd_base
from lychrelf.stationary_arithmetic_classification import signed_powers
from lychrelf.critical_odd_growth import analyze
sys.setrecursionlimit(10000)
rows = []
for base in range(7, 1002, 2):
    modulus = 2*base+7
    if positive_odd_base(base) and 3 in {5*x % modulus for x in signed_powers(modulus)}:
        row = analyze(base)
        rows.append((base, row['pair_count'], row['maximum_entry_delay'],
                     row['minimum_initial_width_for_positive_depth']))
print(len(rows), [row for row in rows if row[2] != 2])
PYSCOUT
```

## 8. Reproduction and verification boundaries

The package consists of:

* [critical_odd_growth.py](../lychrelf/critical_odd_growth.py)
* [certify_critical_odd_growth.py](../scripts/certify_critical_odd_growth.py)
* [validate_critical_odd_growth.py](../scripts/validate_critical_odd_growth.py)
* [test_critical_odd_growth.py](../tests/test_critical_odd_growth.py)

Reproduce from the repository root:

```sh
python3 scripts/certify_critical_odd_growth.py
python3 scripts/validate_critical_odd_growth.py
python3 -m unittest tests.test_critical_odd_growth
```

The [compressed certificate](../results/critical_odd_growth_certificate.json.gz)
contains all eight automata, every avoidance-language root and count,
all exact boundary languages, and both literal controls. The
[independent report](../results/critical_odd_growth_validation.json)
records reconstruction of each complete language. The producer solves
for twice the input pair sum by inverse carry arithmetic. The validator
instead enumerates every input pair sum and computes both columns
forwards; it imports no producer arithmetic or automaton implementation.
The stationary words are checked against the frozen odd-base certificate.

Tests compare both finite-preimage implementations with exhaustive
literal radial arithmetic in bases three and five through source width
five, covering both central parities and width zero. Other tests reject
missing automaton edges, reduced entry ranks, a falsely empty base-51
boundary, an omitted final closure, corrupted literal states, and
unproved claims about all critical bases or arbitrary Q termination.
Sections 4-6 explain the passage from complete finite language identities
to all-width dynamics; this written argument is not a proof-assistant
formalization.

The frozen predecessor is `results/rigidity_checkpoint_verification.json`,
SHA-256 `7b7c56b30e906365ada7fe64fa5b09a3396b37a4327a355915a6d30965230273`.
All 1,248 non-overview bindings are rehashed and preserved. Every file in
this package is new; frozen proof documents and implementations remain
unchanged. No novelty claim is made.
