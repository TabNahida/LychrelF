# An obstruction to stationary center growth in base nineteen

## Result and scope

Let Q act on retained-width base-nineteen words by

    s=c+R_m(c),
    Q(c,m)=(s+R_m(s)+1,m+1), provided s<19^m.

Let S=(16,23,9) denote three opposite digit sums. Every finite Q orbit
starting at width m satisfies the following uniform bound:

> If Q^t(C) begins with S^k and t>=2, then m>=6k.

Consequently there is **no directed cycle of the exact S-growth returns**

    Q^(6q)(C)=S^q C',  q>=1,

at any finite center width. This includes cycles mixing different q.
More strongly, the sum of the q values on any directed path is at most
floor(m/6). Every q-block return factors into q one-block, six-map
returns. These statements are proved below using a finite carry table
and an exact identity valid for every center width.

This rules out the stationary-S growth-cycle strategy for this Q map.
It does not prove termination of arbitrary Q orbits, exclude other
self-similar structures, or prove or disprove ordinary Lychrel existence.
The result uses the exact base-nineteen block S; it is not asserted for
other bases or other padding blocks.

The predecessor checkpoint is
`results/center_padding_checkpoint_verification.json`, SHA-256
`d16b0745cce38d2dfbd1b7d871aa47380bc08061bb2de1f874d6f41889623e62`.
The predecessor's proof of the conditional padding identity
Q(S[C])=S[Q(C)] remains the starting point. The new theorem resolves its
previous uncertainty about longer returns that might bypass six-map
returns; no frozen predecessor file is changed.

## 1. The searches that exposed the obstruction

The new digit-array engine enumerates every radial center through width
eight at all horizons 6q for q=1,...,12, and widths nine and ten at
q=1,2,3. It retains widths, uses both additions literally, and never
stores the evolving integer in a machine integer. A source radial code
uses radix 37 for each pair sum and radix 19 for an odd central digit.
Every exterior split represented by that code has the same first
addition and therefore the same entire future Q trajectory.

The number of one-block edges at widths 0 through 10 is

    0,0,0,0,0,0,8,64,124,2088,4048.

Every tested q>=2 edge count is zero. This is not caused by immediate
termination: 57,577 width-eight radial centers survive 72 Q steps, and
16,898,759 width-ten radial centers survive 18 steps. The obstruction
below explains these zero edge counts without imposing any upper bound
on q: all these source widths are below 12, whereas q>=2 needs width
at least 6q.

The engine writes failure counts at every individual step, survivor
counts at every requested horizon, and every growth edge. A later edge
also records which earlier six-map horizons were growth returns. All
reported edges are independently replayed using Python integers. The
large census is a single digit-array enumeration; edge replay does not
constitute an independent second census of all nonedges. The unbounded
obstruction proved here does not depend on extrapolating that census.

## 2. Necessary preimages of S

Set

    T={7,16} x {23,32} x {0,9}.

Two finite carry facts are central:

1. If a Q output begins S, its source begins with one of the eight
   triples in T.
2. If a Q output begins with a triple in T, that triple is S itself.

These are necessary conditions. Carry paths with an unfilled center
are not used as sufficient realizations of finite words.

Here is a complete specification of the finite relation establishing
the facts. Its state is

    (a,b,d,e,p),

where a and b are the first addition's low and high incoming boundary
carries, d and e are the second addition's boundary carries, and p is
the pending high output digit. Q has roots (0,0,1,h,h), h=0,1. For an
input pair sum u, enumerate b',e' in {0,1} and calculate

    a',z = divmod(u+a,19),
    Z=u+b'-19b,                       require 0<=Z<19,
    d',y = divmod(z+Z+d,19),
    Y=z+Z+e'-19e,                     require 0<=Y<19.

The emitted output pair is y+p; the next state is (a',b',d',e',Y).
The delay p accounts for the output width being one larger than the
input width. Both additions' carries are bits because all legal
column sums are at most 37.

Requiring three consecutive outputs to equal S leaves 16 paths. Their
input triples are exactly T. For a triple whose final symbol is zero,
the possible final states are

    (0,0,0,0,1), (0,0,0,1,2).

For a triple whose final symbol is nine, they are

    (0,0,1,0,0), (0,0,1,1,1).

Requiring any of the other seven T triples as output leaves no path.
These statements cover all sources with at least six digits.

There is one width boundary to close: a five-digit source has a
six-digit output, so its last output pair straddles the single source
center. After the first two pairs, if the state is (a,b,d,e,p) and the
source center is x, the exact closure is

    b,z=divmod(2x+a,19),
    e,y=divmod(2z+d,19),
    final output pair=y+p.

Enumerating x=0,...,18 and the finite paths gives:

| First two output pairs | Possible final output pairs |
| --- | --- |
| (7,23) | 17,19,21,23,25,27,29,31,33,35 |
| (7,32) | none |
| (16,23) | 8,10,12,14,16,18,20,22,24,26 |
| (16,32) | 17,19,21,23,25,27,29,31,33,35 |

None ends in zero or nine. Shorter sources cannot even have a
six-digit output. This proves both carry facts for every retained
width, including the central boundary.

## 3. Exact transport of all eight preimage triples

Let U be any member of T. For a center c of width m, put M=19^m and

    e,h=divmod(c+R_m(c),M).

The outer Q map exists for every such center, including width zero.
Its output has radial prefix (16,23,9+e). The remaining center is

    h+R_m(h)+1+eM,             if U's last symbol is 9,
    h+R_m(h)+(1+e)M,           if U's last symbol is 0.       (1)

Both have retained width m+1. In particular, output S requires e=0,
which is exactly the domain of the inner Q map. Write z=Q(c,m)'s value.
The two possibilities for the output center are then

    z,  z+(M-1).                                           (2)

For verification at all widths, let A and B be the low and high
unnormalized three-column sum polynomials of U, and K=19^3. All A,B
fit three digits. Normalize

    A+R_3(B)+1 = lambda*K+D,
    B+R_3(A) = 19J+mu.

The complete constants are:

| U | A | B | lambda | D | J | mu |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| (7,23,0) | 444 | 2964 | 0 | 529 | 293 | 1 |
| (7,23,9) | 3693 | 2973 | 1 | 168 | 294 | 0 |
| (7,32,0) | 615 | 3135 | 0 | 871 | 311 | 1 |
| (7,32,9) | 3864 | 3144 | 1 | 510 | 312 | 0 |
| (16,23,0) | 453 | 6213 | 0 | 547 | 635 | 1 |
| (16,23,9) | 3702 | 6222 | 1 | 186 | 636 | 0 |
| (16,32,0) | 624 | 6384 | 0 | 889 | 653 | 1 |
| (16,32,9) | 3873 | 6393 | 1 | 528 | 654 | 0 |

Adding e to B changes its reversal by exactly 361e. The low and high
output flanks are D+361e and J. Their radial sums are (16,23,9+e).
The center receives lambda at its low boundary and mu+e at its high
boundary, giving (1). All normalized blocks fit their stated widths;
this is an identity in arbitrary finite centers, not a bounded test.

## 4. The shifted center merges after one more map

Suppose Q(c,m) is defined, with value z and width m+1. Put

    f=z+19^m-1.

If Q(f,m+1) is defined, then f and z have identical radial data and

    Q(f,m+1)=Q(z,m+1).                                     (3)

For m=0, f=z. For m>=1, Q's second sum gives 1<=z<=2*19^m-1, so
z's high digit is zero or one. If z's low digit is positive, adding
19^m-1 subtracts one from that low digit and adds one to the high
digit, changing no other digit. Its opposite sum is unchanged, proving
(3), including equality of the domains.

If z's low digit is zero, subtraction borrows. After the addition,
f's low digit is 18 and its high digit is at least one. Their sum is
at least 19. Therefore the first addition of Q(f) overflows its width,
and Q(f) is undefined. This case cannot occur under the hypothesis.
The argument also covers z=19^m, where f=2*19^m-1.

## 5. Temporal stripping lemma

Assume Q^t(C) exists, t>=2, and begins S. The two preimage facts imply
that every Q^u(C), 1<=u<=t, begins S: work backwards, observing that
the predecessor is itself a Q image whenever u>=2. The initial C
therefore begins a triple U in T; write C=U[c]. In particular, C
has at least six digits.

The first step has e=0 in (1), since its output begins S. The inner
Q(c) is defined, and its actual output center is either z or f from
(2). Every later outer step continues to begin S. The exact S padding
identity therefore forces every corresponding inner Q step to be
defined. In particular Q(f) exists when the shifted branch is used.
Equation (3) merges the shifted branch with Q^2(c).

It follows that, for every u with 2<=u<=t, stripping the first S block
from Q^u(C) leaves exactly Q^u(c), as a retained-width center:

    Q^u(C) = S[Q^u(c)]       in radial exterior notation.   (4)

The exterior digits themselves need not equal an arbitrarily chosen
split. The remaining center is an exact literal integer, and the
source c is shorter than C by six digits.

## 6. Iteration of the lemma and exclusion of growth cycles

Apply (4) recursively. If Q^t(C) begins S^k, then the initial C
begins k triples from T, and stripping them leaves a finite center
of width m-6k. Thus m>=6k. The same induction shows that every
intermediate Q^u(C), 2<=u<=t, already begins S^k. No stationary blocks
are first created at late times by this mechanism.

A path of growth edges with block counts q1,...,qr lifts, using the
known conditional padding identity, to a literal trajectory from its
initial finite center whose endpoint begins S^(q1+...+qr). The bound
therefore gives

    q1+...+qr <= floor(m/6).                               (5)

A directed cycle could be repeated arbitrarily many times and would
violate (5). Hence no cycle exists, independently of the search width
or return durations in the requested family.

There is also an exact factorization result. A return with q blocks
at time 6q already has all those blocks by time six. Strip its first
S block then. The inner trajectory remains defined and transports
the other blocks through the next six maps. Repeat this procedure q
times. These are q actual six-map one-block returns at the same
residual center width. Longer returns cannot bypass the one-block
relation in this specific Q/S system.

Longer edges do exist once the source is wide enough. For example,
S^2[empty] has source width 12 and a genuine twelve-map two-block
return. Also S^3[2] has source width 19 and a genuine eighteen-map
three-block return. Both split into their two or three six-map edges;
neither is a cycle. Their exact integer trajectories and radial codes
are recorded in the certificate. These examples prevent misreading
the obstruction as exclusion of all longer edges.

## 7. Evidence and reproduction

The new implementation files are
`lychrelf/auxiliary_growth_returns.py` and
`scripts/auxiliary_growth_returns.cpp`. The Python module records
every finite preimage path and central closure, all eight block
normalizations, 57,920 literal block controls, and the shifted-center
merger checks. Random temporal controls supplement these identities;
their finite extent is explicit and they are not the proof of (5).

The census can be reproduced by compiling with a C++17 compiler and
running the following arguments (maximum width, maximum q, optional
minimum width):

```sh
g++ -O3 -std=c++17 scripts/auxiliary_growth_returns.cpp -o /tmp/auxiliary-growth-returns
/tmp/auxiliary-growth-returns 8 12
/tmp/auxiliary-growth-returns 10 3 9
```

The result files bind the frozen predecessor, new source hashes,
explicit scope flags, all search rows, every edge replay, and the
finite carry evidence. Proof review must check the temporal stripping
argument as well as the finite tables; agreement of finite searches
alone would not establish the unbounded conclusion.

## 8. Independent verification and the scope of algebraic review

`scripts/validate_auxiliary_growth_returns.py` does not import the
producer's arithmetic. Its carry checker solves the column equations
backwards from a required output pair, enumerating the four boundary
carry bits and solving for the input pair sum. This is independent of
the producer's forward enumeration over all 37 input sums. It rebuilds
all 16 necessary preimage paths and all 112 exact width-five center
closures, including the seven impossible T output prefixes. It also
reconstructs the eight block laws and checks both overflow branches.

Separate literal integer arithmetic verifies all 57,920 T-block center
controls. Of the defined inner Q outputs tested, the shifted center
permits another Q step in 3,095 cases and fails in 545 cases. Every
defined case has the same radial data and next Q value as the unshifted
center. These counts include the empty-center boundary. They are
finite controls of the all-width algebraic identity in Sections 3–4.

The checker replays all 6,332 reported search edges and verifies their
source and target radial codes and earlier-return masks. It also
replays both longer-return examples, including all five individual
six-map factors. The declared census contains 107,868,377 inputs, but
the checker does not perform a second census of every nonedge. Its
report explicitly keeps `independent_second_census_of_all_nonedges`
false. The search totals and absent edges must therefore be understood
as the results of the recorded digit-array census, with independent
edge replay and consistency checks.

The unbounded theorem has a separate algebraic review scope. A reader
must check that the paired-column relation covers every actual Q map,
that the five-digit closure removes its only short-width exception,
that a defined shifted continuation forces the merger in (3), and
that backward persistence permits exact temporal stripping in (4).
The final induction, path lifting, and six-map factorization then give
the all-width conclusion in Section 6. These are mathematical arguments;
the checker does not mechanically formalize them in a proof assistant.
Its finite tables support their premises and cannot substitute for
review of those implications. Neither random controls nor the census
is used as the unbounded proof.

The certificate and validation report are
`results/auxiliary_growth_returns_certificate.json.gz` and
`results/auxiliary_growth_returns_validation.json`. Both bind the frozen
predecessor, and verification preserves all 1,127 predecessor bindings
other than the two permitted overview files. The certificate also binds
the producer, independent checker, tests, and this proof document.

To refresh source bindings while reusing the completed census, save
its existing rows and pass them explicitly to the producer:

```sh
python3 - <<'PY'
import gzip
import json
from pathlib import Path
path = Path('results/auxiliary_growth_returns_certificate.json.gz')
data = json.loads(gzip.decompress(path.read_bytes()))
Path('/tmp/auxiliary_growth_returns_rows.json').write_text(
    json.dumps(data['search_rows']) + '\n')
PY
python3 scripts/certify_auxiliary_growth_returns.py --search-rows /tmp/auxiliary_growth_returns_rows.json
python3 scripts/validate_auxiliary_growth_returns.py
python3 -m unittest tests.test_auxiliary_growth_returns tests.test_auxiliary_growth_returns_validation -v
```

This sequence rebuilds proof evidence, replays the edges, and checks
the recorded census without repeating the large enumeration. Running
the producer without `--search-rows` instead recompiles the engine and
repeats both complete census ranges from Section 7.
