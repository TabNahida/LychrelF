# Uniform plateau termination in bases three and five

## Result and precise scope

For every fixed-width input V, including leading zero digits, the compressed
last-digit-one plateau has at most 17 successful continuations in base three
and at most 14 in base five. The next attempted continuation exits the plateau.
These upper bounds are independent of the input width and are not asserted
sharp. They follow from finite, fully enumerated necessary boundary graphs,
with a separate exhaustive check of every short input.

This is a termination theorem for one part of the compressed dynamics. Exit
means that the last digit of the next raw core becomes two. It does not mean
that the raw core dynamics stops or that an ordinary reverse-and-add orbit
reaches a palindrome. No new ordinary Lychrel number or literature novelty is
claimed. The base-1634 trajectory cap remains unchanged.

## 1. Fixed-width dynamics and the role of predecessor information

Use the [proved physical plateau identity](plateau-backward-languages.md):

```text
W=bV+1, with V at width m,
H=V+R_m(V)+1,
P_b(V)=H+R_m(H), at width m+1, provided H<b^m.
```

Here R_m reverses exactly m digits. Let Z_1 denote the first addition with
terminal carry zero and F_0 the second unrestricted addition, retaining an
extra high digit even when it is zero. Thus P_b=Z_1 F_0 in written order.
The empty input exits immediately since its first sum is one.

Every plateau output belongs to the image of F_0. This necessary predecessor
condition is useful even though the full image is expensive to compute.
The earlier all-base counterfamily shows that unrestricted words with
arbitrarily long identical outer boundaries can have different next decisions.
It does not exclude uniform termination after a bounded number of maps: a
long surviving history imposes additional restrictions.

## 2. A safe boundary carry relation

At radius r, put C=b^r. Let a be the low r-digit block and z the high
r-digit block, both interpreted numerically in their usual place-value order.
For current width at least 2r these blocks are disjoint. Every actual
continuation has one of these output boundaries:

```text
lowH=(a+R_r(z)+1) mod C,
highH=z+R_r(a)+c, c in {0,1}, require highH<C,
newlow=(lowH+R_r(highH)) mod C,
newhigh=floor((highH+R_r(lowH)+d)/b), d in {0,1}.       (1)
```

The high Z_1 block has terminal carry zero, giving highH<C. The carry from
the unobserved interior is c. In F_0 it is d. Because the output grows by
one digit, its top r digits discard the innermost digit of the high block
sum; hence the division by b. This alignment must not be omitted.

The two interior carries are chosen independently. At width 2r there are
extra compatibility constraints, and at greater widths the center may
impose others. Ignoring them adds edges, so (1) is a necessary relation.
Surviving cycles alone do not establish a realizable orbit. Conversely, a
finite path bound for this enlarged relation also bounds every real path.

## 3. A necessary F_0 image-prefix filter

An output of width at least 2r+1 comes from an F_0 source of width at least
2r. We may therefore inspect r complete source digit pairs. A configuration
(c,d,k) records the low incoming carry, high outgoing carry, and pending
high output digit. Initially the possible configurations are

```text
{(0,0,0), (0,1,1)}.
```

Read one output pair (a,z), starting at its outermost ends. For every current
configuration require z=k and enumerate c',d' in {0,1}:

```text
s=a-c+b*c', require 0<=s<=2b-2,
h=s+d'-b*d, require 0<=h<b,
next configuration=(c',d',h).                         (2)
```

These are the ordinary column equations with s the source pair sum. The
pending digit accounts for the growth at the high end. A boundary is retained
exactly when the set after r pairs is nonempty. A true F_0 image always passes.
There is no finite-center compatibility test here, so passing is only
necessary. The theorem uses the threshold 2r+1 throughout, including when
an odd-width image has an even-width source and no central source digit.

## 4. Recurrent refinements and a finite path bound

Start at radius zero with one vertex (0,0) and its self edge. At each radius
r, lift each previously retained vertex (a,z) to

```text
(a+x*b^(r-1), b*z+y), x,y in {0,...,b-1}.
```

Apply (2). Retain all edges from (1) whose projection

```text
pi_r(a,z)=(a mod b^(r-1), floor(z/b))
```

is an internal edge of a cyclic strongly connected component (SCC) in the
previous layer. Only vertices in cyclic SCCs are lifted to the next layer.
A singleton is cyclic exactly when it has a self edge. Keep the transient
vertices and edges in every saved layer for finite path accounting.

Why is this sufficient? A path in a finite graph visits the SCCs in a
condensation DAG order and cannot return to a component after leaving it.
Each segment lying inside a cyclic component lifts to the next graph. All
edges of a child path project inside one fixed parent SCC. Thus a deeper
finite bound controls the length spent within that parent.

For a layer's SCC C, set its internal cost to zero if it is acyclic. For a
cyclic C set the cost to the maximum child-component path distance among
components projecting to C. Starting from an empty deepest recurrent core,
compute in condensation order

```text
distance(C)=cost(C)+max(0, max_{D -> C}(distance(D)+1)). (3)
```

The plus one counts an edge crossing between components. A path may start
anywhere, so the initial zero is required. Taking the maximum distance gives
a bound on its number of edges. Downward induction proves (3), since the
whole internal segment at a parent is a child path. Distinct parent SCCs
cannot be mixed in a child path. This parent-specific accounting is tighter
than charging every parent the global deeper bound.

All original words of width at least 2R+1 satisfy every necessary threshold
through radius R. Widths grow along the path, so the condition persists.
The certificate enumerates the complete graphs at each completed layer;
this is a finite proof over all admissible boundaries, not sampled widths.

## 5. Completed graphs and all-width conclusion

| Base | Radius | Admitted vertices | Edges | Recurrent vertices |
| --- | --- | --- | --- | --- |
| 3 | 1 | 6 | 11 | 2 |
| 3 | 2 | 9 | 11 | 3 |
| 3 | 3 | 12 | 17 | 2 |
| 3 | 4 | 12 | 11 | 1 |
| 3 | 5 | 3 | 0 | 0 |
| 5 | 1 | 10 | 20 | 3 |
| 5 | 2 | 25 | 20 | 1 |
| 5 | 3 | 5 | 0 | 0 |

In base three the sole retained radius-four boundary is (18,37). Its next
admitted lifts are (18,113), (99,113), (180,113), with no edges. In base five
the sole retained radius-two boundary is (2,7). Its next admitted lifts are
(2,39), (27,39), (52,39), (77,39), (102,39), also with no edges.

The bounds from (3), from shallowest to deepest layer, are

```text
base 3: 16,10,8,2,0; R=5, B=16,
base 5: 13,2,0;      R=3, B=13.
```

Thus an F_0 image of width at least 2R+1 has at most B further successful
continuations. An arbitrary input of width at least 2R either exits
immediately or reaches such an image after one continuation. It therefore
has at most B+1 successful continuations.

For smaller widths, one can already deduce a coarse bound B+2R: width zero
exits immediately, while a positive width below 2R needs at most 2R-1
successes to reach width 2R, followed by at most B+1. This justifies a finite
exhaustive computation without assuming the sharper result being checked.

The producer enumerates every radial sum class once. Opposite digit sums
and the center determine the entire first addition, so all representatives
have identical futures. The independent validator enumerates every original
integer instead and computes every column literally, grouping the results
only afterward. The complete maxima are:

```text
base 3 widths 0..9: 0,1,3,6,5,5,5,7,6,7,
base 5 widths 0..5: 0,4,3,3,5,6.
```

These comprise 3,124 and 546 radial classes respectively, independently
checked against 29,524 and 3,906 original inputs. All are below B+1, proving
the advertised all-width bounds 17 and 14.

## 6. Incomplete bases and a failed full-image route

All runs retain the existing 1,000 admitted-candidate cap and maximum radius
16. Other selected bases stop at these frontiers:

| Base | First unfinished radius | Admitted candidates |
| --- | --- | --- |
| 4 | 15 | 1128 |
| 6 | 4 | 1398 |
| 7 | 6 | 1071 |
| 8 | 7 | 1232 |
| 10 | 3 | 2410 |
| 14 | 3 | 7196 |
| 26 | 2 | 2366 |

No bound or infinite survivor is inferred for a capped batch. In particular
these data do not generalize the odd-base results to all odd bases.

An earlier route computed full forward images of P_b on the exact radial
quotient, using the same 20,000-state cap as the inverse-language work. The
first images minimized to 37, 178, and 67 states in bases three, four, and
five. Their second images reached the subset cap, with respectively 3,410,
467, and 2,486 NFA states. Bases six, ten, and fourteen already reached the
subset cap during the first plateau image. This route supplied no infinite
conclusion. Its failure motivated replacing full images by the necessary
prefix filter (2), while retaining complete finite boundary graphs.
The diagnostic script and output below make this failed route reproducible;
its state counts are experimental implementation records, not premises of
the termination proof.

## 7. Reproduction and independent verification

```sh
python3 scripts/certify_plateau_boundary_termination.py
python3 scripts/validate_plateau_boundary_termination.py
python3 -m unittest tests.test_plateau_boundary_termination -v
python3 scripts/probe_plateau_forward_images.py
```

The [certificate](../results/plateau_boundary_termination_certificate.json.gz)
binds the proof note, producer, arithmetic module, and inherited helpers.
The [independent validator](../scripts/validate_plateau_boundary_termination.py)
imports no new producer arithmetic. It uses digitwise sums for (1), enumerates
source digit pairs for (2), verifies SCC strong connectivity in both directions
and exact condensation ranks, and implements (3) using incoming edges. It
checks every lift, edge, cap frontier, short input, and width threshold.
Mutation controls reject omitted edges, altered prefix candidates, understated
bounds, forged completion of a capped base, and an insufficient image width.

All 968 non-overview bindings in the preceding inverse checkpoint remain
unchanged. The proof and controls establish only the stated plateau result;
ordinary trajectories after an exit remain a separate research question.
