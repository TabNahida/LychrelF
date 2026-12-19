# Endpoint restrictions for arbitrary normalized core periods

This note gives structural restrictions on every normalized core return,
without fixing its period or width. It does **not** exclude every primitive
longer period. The restrictions also apply to every normalized core-map
image whose future remains defined indefinitely, whether or not it returns.
Implementation: [`core_endpoints.py`](../lychrelf/core_endpoints.py).

The core map and padding are

$$
\begin{aligned}
z&=w+bR_\ell(w)+b-1-b^\ell,\\
F_{b,\ell}(w)&=z+1+R_{\ell+1}(z),\\
E(W)&=(b-1)W0.
\end{aligned}
$$

Both z and F must fit their specified width ell+1. Leading zeros in
cores are retained. Normalization removes every available E pair. The
[padding identity](long-core-returns.md) shows that this is a partial-map
quotient with exactly the same domain before and after padding.

## 1. A complement coordinate and its exact offset

Set

$$
c=b^\ell-1-w,\qquad B=b^{\ell+1},\qquad
t=c+bR_\ell(c)+1.
$$

Digitwise complementation commutes with fixed-width reversal. Substituting
w=b^ell-1-c and R(w)=b^ell-1-R(c) gives

$$
z=B-2-c-bR_\ell(c)=B-1-t.                         \tag{1}
$$

The trailing **+1 in t is necessary**. Omitting it would produce a
different map and incorrect endpoint recurrences. Thus, whenever the core
map is defined, the complement of its output is

$$
c'=B-1-F(w)=t+R_{\ell+1}(t)-B.                    \tag{2}
$$

Equivalently, c is padded to width ell+1 with a leading zero, added to
its reversal, and incremented by one to form t. The next reverse-add
must overflow once; its leading one is removed to obtain c'. The exact
domain is

$$
1\le t<B,\qquad t+R_{\ell+1}(t)\ge B.             \tag{3}
$$

The upper bound on the last sum is automatically 2B-2. Complement
padding is

$$
\overline{E(W)}=0\,\overline{W}\,(b-1),\qquad
c_E=bc+b-1.                                       \tag{4}
$$

## 2. A carry lemma for every overflowing reverse-add

Take any width-n word t whose reverse-add overflows once. Let

$$
u=t+R_n(t)-b^n.
$$

Normalize u by removing paired leading zeros and trailing maximum
digits. Then the remaining word is nonempty. Its last digit a satisfies
0<=a<=b-2 and its first digit is a or a+1.

To prove this, write the ordinary addition carries from the low end as
k_0,...,k_n. Initially k_0=0 and k_n=1. At a pair of opposite columns,
the raw digit sum is the same number s on both sides, with 0<=s<=2b-2.
Suppose the outside carry conditions are still low=0 and high=1. The two
output digits are then

$$
u_{\rm low}=s-b\alpha,\qquad
u_{\rm high}=s+\beta-b,
\qquad \alpha,\beta\in\{0,1\}.                   \tag{5}
$$

A removable pair (high,low)=(0,b-1) forces s=b-1, alpha=0,
beta=1. It therefore preserves exactly the same outside carry conditions
for the next pair inward. If the pair is not removable, the high digit
can be nonnegative only when s>=b. Then alpha=1 and

$$
u_{\rm low}=s-b\le b-2,\qquad
u_{\rm high}=u_{\rm low}+\beta.                   \tag{6}
$$

Removing all pairs from an even-width word would force its single middle
carry to be both zero and one, which is impossible. With one central
digit remaining, its output is 2t_mid-b and is at most b-2. This handles
the odd-width center and proves the lemma, including nonemptiness.

Applying the lemma to (2), then complementing back, proves:

> Every normalized core-map image is nonempty, has a nonzero last digit
> d, and has first digit d or d-1.

In particular every normalized return core obeys this condition. It
allows a leading zero when d=1; canonical positive-word assumptions
must not be imposed on cores.

## 3. Endpoint evolution between padding removals

Consider a nonempty core with last digit d>=1. Its complement has last
digit a=b-1-d<=b-2. In the addition forming t, the low digit is a+1,
with no outgoing low carry. If e is the carry into its top column, the
high digit is a+e, where e is a bit. Hence the raw outer pair sum in the
second reverse-add is

$$
s=2a+1+e=2b-1-2d+e.                              \tag{7}
$$

There are two valid possibilities.

* **No padding removal:** s>=b, and the last digit of the output core is
  $$d'=2d-e\in\{2d-1,2d\}.                         \tag{8}$$
* **At least one padding pair removed:** s=b-1 and the high inward carry
  is one. Equation (7) then gives
  $$2d=b+e.                                       \tag{9}$$

Define q=ceil(b/2). Equation (9) says that padding can be removed only
when d=q. The required e is zero for even b and one for odd b. This is
a necessary condition; it does not guarantee a valid padding removal.
The exceptional input d=0 was deliberately excluded: it can also cause
padding removal, but never occurs in a normalized map image by Section 2.

Validity itself requires s>=b-1 and therefore d<=q. In particular a
core with positive last digit greater than q has no valid next map.

Without padding removal the last digit never decreases. Equality in
(8) occurs only at d=1,e=1. For every d>=2,

$$
d'-1\ge2(d-1).                                    \tag{10}
$$

Thus a valid infinite future cannot avoid padding forever after it
reaches a last digit at least two. A last digit of one can remain one
for several steps; the argument does not bound the length of that
plateau or assert that it can last forever in an actual full core orbit.

## 4. A finite endpoint set for every infinite surviving orbit

Define the halving sequence

$$
D_b=\{q,\lceil q/2\rceil,\lceil q/4\rceil,\ldots,1\}.
                                                               \tag{11}
$$

Every normalized core-map image with an indefinitely defined future has
last digit in D_b. Consequently this holds for every normalized return,
at every radius.

For d>=2, (10) forces a future padding removal if the orbit does not
fail first. Its last digit immediately before that removal is q.
The predecessor of a known next digit x under (8) is uniquely

$$
d=\lceil x/2\rceil,\qquad e=x\bmod2.              \tag{12}
$$

Tracing backwards to the current core gives (11). Digit one is already
included and requires no claim that padding will eventually occur.
For d>=2 in D_b, its location in the strictly descending part of this
sequence also fixes the number of steps until the next padding removal
along any indefinitely surviving orbit. The endpoint itinerary between
removals is forced; after a removal, inner digits determine the reset.

| Base | Possible last digits of a surviving normalized core |
|---|---|
| 2 | 1 |
| 4 | 2, 1 |
| 6 | 3, 2, 1 |
| 10 | 5, 3, 2, 1 |
| 14 | 7, 4, 2, 1 |
| 20 | 10, 5, 3, 2, 1 |
| 24 | 12, 6, 3, 2, 1 |
| 26 | 13, 7, 4, 2, 1 |
| 36 | 18, 9, 5, 3, 2, 1 |

For base 26 this contains the two last digits 7 and 13 of the complete
radius-one language, but does not exclude longer returns using 1, 2,
or 4. It therefore complements rather than replaces the full carry graph.

### Explicit bounded failure for a forbidden positive digit

Suppose d>=1 does not belong to D_b. Then d>=2. It cannot reach q by
nonpadding steps, by (12), and hence cannot remove any padding. If d>q
the next step fails. Otherwise, let K be the first nonnegative integer
with

$$
2^K(d-1)+1>q.                                     \tag{13}
$$

At most K successive maps can be defined: if they all succeed, the
resulting last digit exceeds q and the following map fails. This bound
holds for any starting width and any leading digit; it does not require
the image endpoint condition from Section 2. The implementation exposes
this exact integer bound without floating-point logarithms.

## 5. Limitations and a discarded monotonicity conjecture

These results do not prove that all normalized cycles have period two.
A cycle may contain different padding-removal counts, and a last-digit
one plateau prevents a uniform bound on the gap between removals from
endpoint information alone. Width balance still gives m=2g, where m is
the number of core maps and g is the total number of removed pairs.

One tempting scalar invariant is

$$
J(w,\ell)=\frac{(b^\ell-w)^2}{b^\ell},
$$

which is unchanged by E. However J after two valid maps can move in
either direction. In base four, the width-one core w=1 has

$$
F(1)=6,\quad F^2(1)=59,\quad
J(1,1)=9/4>25/64=J(59,3).
$$

The width-two core w=1 instead has

$$
F(1)=9,\quad F^2(1)=101,\quad
J(1,2)=225/16<24025/256=J(101,4).
$$

All four steps are width-valid. Thus this natural padding-invariant
quantity is not a universal monotone for the two-map dynamics. These
examples do not rule out more restricted monotonicity statements.

## 6. Reproducible finite checks

[`validate_core_endpoint_dynamics.py`](../scripts/validate_core_endpoint_dynamics.py)
uses direct fixed-width integer reversal to check the complement identity,
the overflowing-addition lemma, endpoint transitions, forbidden-digit
failure bounds, and preservation of every small returning core by the
candidate filter. It also reruns a congruence-guided radius-three search
over a stated finite set of small cores; its absence of a new witness is
only a bounded result. Exact counts and limits are saved in
[`core_endpoint_dynamics_validation.json`](../results/core_endpoint_dynamics_validation.json).

```bash
python3 scripts/validate_core_endpoint_dynamics.py
```

The saved run checked 33,376 overflowing-addition lemma instances,
282,266 complement/domain identities, 143,654 normalized-image endpoint
conditions, and 179,027 forbidden-digit lifetime bounds. All 12 returns
found among 30,933 small fixed-radius checks passed the endpoint filter.
The radius-three search covered 1,637,943 fixed-width values before
filtering: the two modular checks retained 84,812 and the endpoint
conditions retained 9,008 for direct evaluation. No radius-three return
was found in that finite scope.

An independent algebra review of
[`core-period-congruences.md`](core-period-congruences.md) and its Python
implementation found no discrepancy: the factor of three is retained
in the b-1 checksum, the b+1 residue has the correct width parity, and
the generalized CRT handles the possible common factor two. Its five
focused tests also passed during this review. This review is separate
from the endpoint proofs above.
