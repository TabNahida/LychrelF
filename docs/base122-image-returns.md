# Exact-image-compatible finite base-122 returns

## Result and proof boundary

This experiment finds seven positive finite edges whose source and target
both belong to the exact residual image language L. Each is an eight-map
edge `Fhat^8(C)=U(D)` in complete radial coordinates, including the middle
digit. Every displayed source has exactly one U-padding layer and every
target has none. Independent integer replay strips the layer and verifies
`Fhat^8(E)=D` when `C=U(E)`. These are padding-consuming finite paths.
Both endpoints of every edge eventually terminate.

The 41 retained queries comprise seven SAT results, 18 UNSAT diagnostics,
and 16 UNKNOWN results. No positive cycle or infinite seed was found.
UNSAT is not independently certified and is not used as a proof premise.
The archive includes the exceptional cycle totals K=10 and K=110, with
both equal and unequal positive edge lengths. No modular exception was
silently dropped.

The companion [padding-rank theorem](base122-padding-rank.md), developed separately from these
solver results, supplies the structural all-width exclusion. Its exact
backward law is that an L source whose next image is U(Y) must itself
be U(Z), with Z in L and Fhat(Z)=Y. Consequently U-padding depth cannot
increase along L orbits and decreases by at least k on a normalized
k-half-block return edge. The solver package itself establishes only the
finite positive witnesses and the exact retained query scopes. It does
not use its UNSAT answers to certify that structural theorem.

That dependency is frozen by the certificate
`results/base122_padding_rank_certificate.json.gz`, SHA-256
`72a74538dc4a6d0e36218d6f4119ecf8b098242199497ee6a5a71d97f3421368`,
and its independent validation report, SHA-256
`eb2342160f8ef68d51856ab757b7e9ae8bd98b56e3e2812ff6255b367e544d06`.
The present checker verifies those exact bytes, their claim scope, and
every source binding in the rank certificate. It does not rerun the
rank package's complete reconstruction.

## Exact arithmetic and the image constraint

Retain n base-122 digits, including zeros. With M=122^n define

    h=c+R_n(c)+1-M,
    Fhat(c,n)=(113M-1-h-R_n(h),n+1),  0<=h<M.

A radial state consists of opposite digit sums in 0..242 and an actual
middle digit in 0..121 when n is odd. Put

    P=(199,109,129,116), Pbar=242-P,
    U(C)=P[J(C)], J_n(c)=M-1-c.

The frozen [exact image theorem](base122-center-images.md) says that C
belongs to L if and only if U(C) has a literal Fhat preimage of width
n+7. Equivalently U^k(C) has a preimage for any specified k>=1. Therefore
the new query does not relax central closure or use an unrestricted
carry-frontier approximation. It declares an actual source p for U(C)
and encodes the complete one-step addition at every queried vertex.
Even the final vertex of an open path receives its own such witness.

For a little-endian source word x, the first carry row is

    x_i+x_(n-1-i)+a_i = h_i+122*a_(i+1),
    a_0=1, a_n=1.

The outside carry one is equivalent to the exact first domain. For the
second row, with b_0=0, declare output digits y_i and impose

    h_i+h_(n-1-i)+b_i = (121-y_i)+122*b_(i+1),
    y_n=112-b_n.

These are precisely the base-122 columns of the stated whole-integer
formula. They handle width zero as well: Fhat(0,0)=(112,1). All digit
variables lie in 0..121 and all carry variables are Boolean. Eight-bit
unsigned arithmetic suffices because every addition side is at most 243;
all subtractions displayed here are nonnegative within their digit
bounds. Modular digit sums use wider vectors large enough to prevent
wraparound, including the shifted nonnegative alternating sums.

For each opposite pair the source representative satisfies
`low=121 or high=0`. This is the unique realization
`low=min(s,121), high=max(s-121,0)`. It loses no source: c+R_n(c), the
first domain, and the entire next literal output depend only on the
radial sums and middle digit. It applies equally to the image witnesses.

An edge of length k encodes 8k complete maps. The final radial word must
have the k alternating P,Pbar blocks, followed by the target word,
complemented exactly when k is odd. A cycle identifies the last target
with the first vertex; an open path retains its extra endpoint. Every
actual intermediate integer is stored for each SAT model.

## Residue filters and exact query scope

The frozen residue law is

    d-95 = 46^k*(c-95) mod 121.

For a cycle of total K, use c=95 mod121 only when 10 does not divide K.
When 10 divides K but 110 does not, use only c=7 mod11. When 110 divides
K, impose neither condition. At odd width the cycle vertices additionally
have residue112 mod123. These necessary cycle conditions are not applied
to unrestricted open paths. The explicit image constraint remains on
all vertices in every case.

The `nonprefix` queries additionally forbid the first source radial word
from starting with P. They were launched to test whether exact image
membership forces inherited padding. Their UNSAT results suggested the
separate structural argument; they do not prove it.

Every query requests a 10,000 ms solver timeout. Reported wall time also
includes parsing and other solver work and can exceed that value. The
retained solver was libz3.so.4, version 4.8.12.0. Query regeneration uses
the producer's encoding and is not an independent proof of the encoding.
The separate validator uses whole integers to check all SAT witnesses.

In the table, the vector lists positive half-block counts on successive
edges. `1 x m` means m entries equal to one. `P forbidden` applies only
to the first source; otherwise P is allowed. Indexing matches the JSON
and compressed exact SMT-LIB archive.

| Index | Width | Half-block vector | Shape | First-source P | Result |
| ---: | ---: | :--- | :--- | :--- | :--- |
| 0 | 10 | 1 | cycle | allowed | unsat |
| 1 | 12 | 1 | cycle | allowed | unsat |
| 2 | 16 | 1 | cycle | allowed | unsat |
| 3 | 10 | 1, 1 | cycle | allowed | unsat |
| 4 | 12 | 1, 1 | cycle | allowed | unsat |
| 5 | 16 | 1, 1 | cycle | allowed | unknown |
| 6 | 10 | 1, 2 | cycle | allowed | unsat |
| 7 | 12 | 1, 2 | cycle | allowed | unknown |
| 8 | 12 | 1 x 10 | cycle | allowed | unknown |
| 9 | 12 | 1 x 110 | cycle | allowed | unknown |
| 10 | 10 | 1 | path | allowed | sat |
| 11 | 12 | 1 | path | allowed | sat |
| 12 | 16 | 1 | path | allowed | sat |
| 13 | 10 | 1, 1 | path | allowed | unsat |
| 14 | 12 | 1, 1 | path | allowed | unsat |
| 15 | 16 | 1, 1 | path | allowed | unsat |
| 16 | 12 | 1, 2 | path | allowed | unknown |
| 17 | 16 | 1, 2 | path | allowed | unknown |
| 18 | 16 | 2 | path | allowed | unknown |
| 19 | 20 | 1 | path | allowed | sat |
| 20 | 10 | 1 | path | forbidden | unsat |
| 21 | 12 | 1 | path | forbidden | unsat |
| 22 | 16 | 1 | path | forbidden | unsat |
| 23 | 20 | 1 | path | forbidden | unsat |
| 24 | 24 | 1 | path | forbidden | unsat |
| 25 | 10 | 2 | path | forbidden | unsat |
| 26 | 12 | 2 | path | forbidden | unsat |
| 27 | 16 | 2 | path | forbidden | unknown |
| 28 | 24 | 1 | cycle | allowed | unknown |
| 29 | 32 | 1 | cycle | allowed | unknown |
| 30 | 48 | 1 | cycle | allowed | unknown |
| 31 | 64 | 1 | cycle | allowed | unknown |
| 32 | 24 | 1, 1 | cycle | allowed | unknown |
| 33 | 24 | 1, 2 | cycle | allowed | unknown |
| 34 | 12 | 1 x 8, 2 | cycle | allowed | unknown |
| 35 | 12 | 1 x 108, 2 | cycle | allowed | unknown |
| 36 | 11 | 1 | path | allowed | sat |
| 37 | 13 | 1 | path | allowed | sat |
| 38 | 17 | 1 | path | allowed | sat |
| 39 | 13 | 1 | cycle | allowed | unsat |
| 40 | 17 | 1 | cycle | allowed | unsat |

The query archive contains 25,728,838 uncompressed SMT-LIB bytes. Counts
are numbers of bounded queries, not numbers of enumerated radial sources.
Neither UNKNOWN nor UNSAT supports an all-width conclusion here.

## Seven positive witnesses

The full source/target radial states, literal U-preimages, and every
intermediate edge integer are retained in
`results/base122_image_returns_solver_probe.json`. The certificate also
retains every intermediate integer after stripping the source U layer.
Successful lifetime counts exclude the first failed map.

| Width | Source radial pairs; middle when present | Target radial pairs; middle when present | Source lifetime | Target lifetime |
| ---: | :--- | :--- | ---: | ---: |
| 10 | (199,109,129,116,21) | (176,171,112,40,92) | 54 | 11 |
| 12 | (199,109,129,116,50,94) | (173,90,82,148,165,146) | 84 | 35 |
| 16 | (199,109,129,116,39,142,114,96) | (132,36,125,120,24,90,116,149) | 80 | 14 |
| 20 | (199,109,129,116,8,142,98,128,136,205) | (212,216,199,100,110,171,198,124,25,34) | 62 | 16 |
| 11 | (199,109,129,116,89); 80 | (216,199,168,165,165); 73 | 62 | 4 |
| 13 | (199,109,129,116,114,130); 25 | (137,30,68,154,133,133); 91 | 83 | 33 |
| 17 | (199,109,129,116,56,158,205,179); 85 | (219,176,105,138,195,174,157,155); 79 | 57 | 7 |

For the width-ten example, canonical representatives are

    C=467020636536952995807,
    D=331761007601030001123.

Literal width-seventeen preimages of U(C) and U(D) are respectively

    41932617978582067146256201686319519,
    41932617493790952802590039298924079.

Their literal outputs, both of width eighteen, are

    33120526843716206712471132160675415995,
    33120527004465164350118104253923496211.

The eight-map output from C is

    32826721967673628888368248559259701772,

whose radial state is U(D). Radial equality is the required relation;
the output need not have the canonical digit split of U(D).

Stripping U from C leaves the width-two radial pair221, represented by
E=12321. Its entire eight-step trajectory is

    (12321,2)
    (1657291,3)
    (204202558,4)
    (24862380637,5)
    (3046035036319,6)
    (368460980164411,7)
    (44920683798767980,8)
    (5487680604289013563,9)
    (667785707112440341939,10).

The last state is radially D. Hence this positive return is the existing
finite eight-step core trajectory transported through one outer U layer.
The same stripping calculation succeeds for all seven witnesses. Each
has source depth one and target depth zero. Image admissibility permits
these finite edges but supplies no renewable source of padding.

The frozen theorem explains the stripping for an arbitrary L-source
edge, not only these seven instances. Every actual Fhat output belongs
to L, and removing a U layer preserves L membership. Starting from the
last equation `Fhat(X)=U^k(D)`, apply backward rigidity through all 8k
maps. This propagates one U layer to the initial source and produces a
defined inner trajectory. Repeat for each of the k layers. The result is

    C=U^k(E), Fhat^(8k)(E)=D,
    width(E)=width(C)-8k, E in L.

The exact width-seven boundary in the rank theorem prevents stripping
across a nonexistent center. In particular, an L-source edge requires
width(C)>=8k. If nu denotes U-padding depth, monotonicity along the inner
orbit gives

    nu(D)+k <= nu(C).

For the seven retained edges the inequality is sharp: 0+1=1. The
validator recomputes these depths and stores the nonnegative slack,
which is zero in every case. On any path the inequalities telescope;
the total half-block count cannot exceed the initial depth. On a cycle
the ranks cancel and the strictly positive block counts cannot. This is
the separately certified reason the selected cycle mechanism is ruled
out even when K is divisible by 10 or 110. No statement here excludes
infinite broad or narrow trajectories using a different mechanism.

## Verification and preserved inputs

The independent checker reconstructs each SAT vertex and image witness
using the whole-integer Fhat formula. Its proof of L membership is the
actual U-preimage, so it does not depend on trusting the image DFA or
the producer's membership call. It checks every intermediate edge value,
all endpoint and center closures, the peeled eight-map traces, and the
first failed map for each of the fourteen endpoint lifetimes. It then
regenerates all exact queries, compares every declared scope and digest,
and checks that non-SAT records contain no invented witness.
It also checks the frozen rank dependency and rejects a withdrawn
backward-law premise, a mismatched certificate digest, an unsuccessful
dependency report, or an expanded universal-termination claim. These
dependency checks preserve the separate roles of the all-width theorem
and the finite solver evidence.

Mutation tests reject changed preimages, changed or missing intermediate
steps, a forged cycle, a deleted image equation, and an unsupported
mod121 filter on an exceptional K=110 cycle. A regression control also
rejects the older valid return source that lies outside L. No full-suite
or integration output is written by this package.

```sh
python3 scripts/probe_base122_image_returns.py
python3 scripts/certify_base122_image_returns.py
python3 scripts/validate_base122_image_returns.py
python3 -m unittest tests.test_base122_image_returns -v
```

Re-running the optional solver probe may choose different witnesses or
statuses under its time limit; the certificate records the retained run.
The current source, report and query bytes are bound together. The
predecessor is `results/twisted_checkpoint_verification.json`, SHA-256
`83b132e6af0fcdf259f4bfb4500fb5f7ab0198a1486ae650afd2a4094440fdb3`.
All 3,214 non-overview bindings are preserved. All new proof claims in
this package concern finite witnessed equalities; the separate structural
rank theorem is explicitly bound and does not derive from uncertified
solver answers.
