# Every critical-prefix intermediate has a compatible two-step orbit

Fix a stationary-positive odd base `b=2m+1>5` with a critical site.
Let j be the first critical index, `p=j+2`, and `T=S[:p]`. Let ell
be the preceding consecutive run of unequal reference classes, as in
[the exact intermediate classification](critical-prefix-two-predecessor-projection.md).
That theorem gives exactly `3(ell+1)` possible prefix words C in the
unrestricted relation `W -> C -> T`.

**Theorem.** Every one of these C occurs on a single actual retained-word
trajectory

    X -> Q(X) -> Q^2(X),

where X has width exactly `2p+1`, the first p radial pairs of Q(X)
are C, and the first p radial pairs of Q^2(X) are T. Both maps are
defined. Consequently the actual two-step projection, over initial
widths at least 2p, is exactly the same `3(ell+1)`-word list. Requiring
one compatible evolving center deletes no word at this depth.

This is a uniform construction in the base and prefix length, not a
claim inferred from witness searches. It does not prescribe short-kernel
ancestry, assert arbitrary concatenation of projected edges, or give
an entry-time bound. All widths retain leading zero digits.

## 1. The exact center splice

Take a raw prefix path of p pairs with terminal state
`q=(a,d,e,f,k)`, in the convention of
[the one-step predecessor theorem](odd-stationary-preimages.md).
Let I be its actual source center, of retained width w, and `B=b^w`.
Define

    I+R_w(I)+a = d*B+V,
    V+R_w(V)+e = f*B+O,       0<=V,O<B.              (1)

The path closes with this center exactly when its outgoing first and
second bits are the prescribed d and f. If it closes, the remaining
center of the actual output, after removing p outside pairs, is

    J=O+k*B, retained width w+1.                     (2)

Indeed the low p output digits are the first p low columns. The high p
output digits include the appended carry and only p-1 old high columns.
The next old high output digit is precisely the pending digit k, so it
is appended above the second residue O. This proves (2), including
w=0. It explains why closing two prefix edges separately does not
usually close their composition.

For a second raw path with terminal state `(a',d',e',f',k')`, this
same J must supply the actual outgoing carries `d',f'` at incoming
bits `a',e'`. No new tail may be substituted between the maps.

## 2. The second path needs one fixed first-carry condition

For a listed C, write its bit representation

    C_i=S_i+m*(beta_i+d_i-1).

The one-step bit construction supplies `C -> T` with terminal state

    (c_p,d_p,beta_(p-1),F,r_p-beta_(p-1)+F),          (3)

for either `F=0` or `F=1`. Both are legal because the final reference
value is interior: `r_p=b-2` after critical A, or `r_p=1` after
critical D. In particular, once the actual center J has the required
first response, its actual second response simply selects F in (3).
There is no extra second-carry restriction at this final noncritical
cut. The necessary and sufficient center condition is therefore

    critical A: epsilon_0(J)=1,    (c_p,d_p)=(0,1);
    critical D: epsilon_1(J)=0,    (c_p,d_p)=(1,0).   (4)

This uses the actual first and second responses of J; it does not set
a freely guessed inner carry.

## 3. One digit closes both maps

Use the explicit predecessor construction from the intermediate
classification. Its last raw state has the form

    (a,d,f,f,k),

with constant second carry f and endpoint pending digit k satisfying

| First critical class | f | Possible k |
|---|---:|---|
| A | 1 | `2m-1, m-1` |
| D | 0 | `1, m+1` |

Here m>=4, as established in the preceding theorem. Put
`delta=a xor d`. Choose the single source center digit c by

| Class | d=0 | d=1 |
|---|---|---|
| A | `c=m-a` | `c=2m` |
| D | `c=0` | `c=m+1-a` |

All four formulas give digits in `[0,2m]`. The first and second center
equations in (1), now with B=b and e=f, are exactly:

| Class | First residue v | Second residue o |
|---|---|---|
| A | `2m-delta` | `2m-2delta` |
| D | `delta` | `2delta` |

In every case `2c+a=d*b+v` and `2v+f=f*b+o`. Thus the chosen digit
closes the constructed first path with its specified outgoing bits.
By the splice lemma, the actual next center has low-first digits

    J=[o,k].                                        (5)

For a two-digit word with pair sum A, its first outgoing carry at
incoming zero is one exactly when A>=b. At incoming one its first
outgoing carry is zero exactly when A<=b-2. At critical A,

    o+k >= (2m-2)+(m-1)=3m-3 >= 2m+1=b.             (6)

At critical D,

    o+k <= 2+(m+1)=m+3 <= 2m-1=b-2.                 (7)

Both final inequalities hold for every m>=4. Equations (5)-(7) prove
the required first responses (4), so the *same* intermediate center
closes the second path. This proves the theorem.

To turn the predecessor pair sums into a literal X, split each sum x
as `min(x,b-1)` and `x-min(x,b-1)`, using those as the opposite low
and high digits, and place c between the p pairs. The pair-sum column
equations are independent of this splitting. This gives retained
widths `2p+1,2p+2,2p+3` for the three actual states.

## 4. An exact obstruction when the first center is empty

The endpoint-N words in the earlier classification are:

* the pulse on `j-1,j,j+1`;
* for each early position `j-ell-1<=i<=j-2`, the early defect alone,
  or the early defect together with the changes at both j and j+1.

There are `2ell+1` such words. They cannot occur in the actual
two-step projection from initial width exactly 2p. An empty first
center forces `a=d` and `e=f` at the first path's terminal state.
The earlier exact-lift theorem applies to every accepted first path,
not just the constructor: `rho_p=r_p+m*h_p`. Hence its pending
digit k equals rho_p, and the actual intermediate center is the
single digit k. At an endpoint-N word,

    critical A: k=m-1,  epsilon_0([k])=0;
    critical D: k=m+1,  epsilon_1([k])=1.

Both contradict (4). Thus within the genuine-pair domain of initial
width at least 2p, these `2ell+1` words require width at least `2p+1`,
and the construction above attains that bound. This statement does
not analyze the shorter-source case in which a map creates a new
genuine pair at the center. No minimal-width classification is claimed
for the remaining endpoint-U words.

## 5. Actual critical-cut crossings and limits

Every listed word other than T has its first defect before the critical
site: at j-1 for the two pulse words, or at the chosen early index i
for the other words. The constructed second map matches through j+1.
It therefore crosses the critical cut with an increase of at least
three in the exact stationary-prefix length. The uniform constructions
show that the critical cut alone is not an absolute barrier for
arbitrary finite seeds, even when one genuine predecessor is required.
They respect the earlier local critical-column repair rule, since
their first defect is outside that column.

There is no K3 or K4 ancestry assertion. The construction supplies
one compatible pair of maps, not arbitrary past depth, an infinite
orbit, or a return at a short kernel's prescribed horizon.

## 6. Verification

The new verifier checks all eight choices of class and incoming first
bits by integer-affine identities and inequalities on the full half-line
m>=4. It checks both endpoint choices in each class, including (6)-(7)
and the empty-center obstruction. No finite maximum base is used for
these arithmetic certificates.

Independent controls read the frozen predecessor constructions and
apply the specified new one-digit centers to all 42 intermediate words
in bases 51, 65, 75, 147 and 515. They use literal retained-width integer
reversal for both maps, reconstruct both actual carry paths, and verify
the center splice `[o,k]`. These are 84 actual Q maps and 3,828 addition
columns: 37 new entries into T and five retentions. All three retained
words and their integers are saved in the report. These controls support
the uniform proof; their upper bounds do not limit its quantifiers.

Run `python3 -B scripts/verify_critical_prefix_actual_two_step_attainment.py`.
It writes only
[the new report](../results/critical_prefix_actual_two_step_attainment.json).
All prior artifacts remain frozen.
