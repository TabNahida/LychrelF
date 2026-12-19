# Carry provenance, guarded exterior evolution, and failed quotient shortcuts

## What this continuation resolves

The preceding [arithmetic continuation](odd-center-arithmetic-research-continuation.md)
left a finite observation: in seven bases, every surviving local center
missed the stationary word within its first five radial pairs at the
prescribed entry horizons. This continuation investigates why, rather
than treating the observation as a universal theorem.

The main positive result is an exact local update for radial prefixes on
an explicitly guarded domain, valid in every integer base b>=2 and for
every interior completion. Exact startup calculations identify which
short centers can first acquire the stationary head. Counterexamples
show that a time-uniform four-pair bound and an unrestricted deterministic
finite-window model are false. A new congruence for the stationary shell
also proves that the natural larger modulus b^2-1 gives no additional
D4 target restriction.

These results narrow the remaining problem to actual carry provenance
and the particular entry times. They do not settle the universal
center-return graph, arbitrary auxiliary termination, or ordinary
Lychrel existence.

## 1. Exact local evolution with a checkable domain

For a retained word of width n, define

    v=x+R_n(x)<b^n, Q_b(x,n)=(v+R_n(v)+1,n+1).

Its source radial sums are A_j=x_j+x_(n-1-j), outside inward. A
reversal-addition column has outgoing carry independent of the incoming
carry unless its pair sum is b-1. Such a neutral sum propagates the
incoming carry unchanged. This elementary fact is the missing
provenance condition in a model with arbitrary boundary carries.

The [guarded local theorem](guarded-radial-dynamics.md) gives the precise
replacement. Supply k+1 genuine disjoint pairs A_0,...,A_k, so the
source width is at least 2k+2. Suppose every A_j differs from b-1 and
A_0<=b-2. Put h_j=[A_j>=b] and

    U_0=2A_0+h_1,
    U_j=2A_j-2b*h_j+h_(j-1)+h_(j+1), 1<=j<k.

If every U_j also differs from b-1, the first k output pairs are

    B_0=F(U_0)+1,
    B_j=F(U_j)+F(U_(j-1)),
    F(u)=u-(b-1)[u>=b].

The first sum is defined for every interior completion. No knowledge
of deeper digits is needed. Repeating a certified step consumes one
lookahead pair each time, giving an exact finite temporal cone. One
lookahead pair is sometimes necessary even on this domain.

The new reusable module explicitly distinguishes a certified update,
a proved first-sum overflow, and an unresolved guard. Independent
review checks the carry proof, the increase in retained width, and the
shift of high-side pairing. It compares 151896 realized retained words
and 48148 temporal cones with independent integer reversal. Unknown
cases include both defined and undefined words, so treating a failed
guard as termination would be a concrete error.

## 2. Actual head acquisition from the short center families

The [head-provenance theorem](odd-kernel-head-provenance.md) retains the
two actual inward high carries, epsilon and eta, from the first and
second addition. For b=2m+1, source outer sum A, and a defined Q map,

    B=2A+epsilon+1-2m[A>=m]-[A=m and epsilon=eta=0].

The first high carry is fixed by scanning the inner radial sums from
outside inward to the first sum not equal to b-1. It is one exactly
when that sum is at least b; an all-neutral inner word retains its
initial carry. The same rule applies to the second addition's inner
word, with its actual initial carry. Thus the bits in the head formula
are not free choices.

In the valuation-three family m=1 modulo8, m>=9, the stationary head
is S_0=b-3 and the next symbol is S_1=b+4. The exact early results are:

* No K3(T)=2T(b+1)+1 acquires S_0 at its first map.
* At its second map, exactly T=(m-5)/4 acquires S_0 when m>=17;
  no T does so at m=9. Its full output digits, least significant first,
  are [b-3,b-28,b-28,b-4,0]. Its second pair is 2b-32, unequal to S_1.
* For K4(W), only W=2m-3 has S_0 initially or at its first image.
  Its second radial pair disagrees with S_1 at both times.

These are unbounded parameter statements, proved by exact digit and
carry calculations. They classify the stated startup times, not the
much later graph horizon. A particularly useful false-positive family
is K3((m-3)/2): its initial head could be mapped to S_0 if epsilon
were freely set to one, but its actual inner first sum gives epsilon
zero. Its true next head is b-4.

The author's checker covers 11148 complete short words, 132224 complete
small kernels, and six much larger parameter families. A distinct root
reconstruction uses the older whole-integer Q engine on another bounded
startup set and the explicit attained and false-positive families.

## 3. A concrete failure of the time-uniform prefix interpretation

In base515, S has 120 pairs. The retained-width-four source

    K4(225)=120345653

has five correct exterior S pairs at every time154 through159. It
then loses the fifth pair at160 and eventually has no matching first
pair at either candidate entry horizon239 or240. The different source
K4(147)=78809717 reaches five pairs at162, loses one at163, and has
two matching pairs at both horizons.

The [prefix exploration](valthree-prefix-dynamics-exploration.md) saves
the full event lists and definedness checks. Independent complete
integer reconstructions reproduce both counterexamples. Consequently
the original bounded horizon observation cannot be explained by a
theorem that every kernel always has at most four matching pairs.

The exploration also follows 114 selected long extensions and 1280
vertices selected uniformly within five larger bases using a fixed seed.
No five-pair horizon match is found. These selections are not complete
graphs and do not resolve the original horizon question. Another
trajectory gains its third matching pair only at time2428, so a short
burn-in cannot certify that alignment has stabilized. Observed one-pair
erosion is consistent with the already proved stationary-buffer theorem;
it is not counted here as a new theorem.

## 4. Why larger scalar moduli and unguarded windows do not close the gap

The [higher-modulus analysis](odd-center-return-higher-modulus-obstructions.md)
first proves an exact quotient at D=b^2-1:

    Q(x,n)=4x+1 mod D if n is odd,
    Q(x,n)=2(b+1)x+1 mod D if n is even.

For a stationary word with the D4 padding hypotheses, write
h=sum S_j*b^j. Exact two-step padding yields the new shell identity

    h+b^L=1 modulo b^2-1.

Careful integer divisibility handles the common factor two of b-1 and
b+1. Substituting the K3 family shows that the D4 target condition is
exactly the previous affine permutation modulo m. This modulus cannot
rule out an additional target or cycle by itself.

For every b>=2 and k>=3, explicit same-width sources congruent modulo
b^k-1, or modulo b^k+1, have defined Q maps but different output
residues. Thus a single residue with width cannot define a generic
higher-modulus Q recurrence. This is a statement about unrestricted
retained words, not a refutation of every invariant on a special orbit.

There is also a stronger obstruction to a generic exterior model.
For any odd b and any p>=1, let m=(b-1)/2 and form the two retained
words, least significant first,

    Y_0=[0^p,0,0,0,m^p],
    Y_D=[0^p,b-1,b-1,0,m^p], D=b^2-1.

They have the same width, the same p outer digit pairs, and the same
residue modulo D. Both Q maps are defined, but their first output
radial sums differ. A neutral run carries information from the center
across any prescribed finite window. Therefore a model using only a
fixed outer window, width, and the full mod-D residue cannot be exact
for arbitrary inputs. This explains why the guarded theorem must
explicitly stop when its hypotheses fail.

## 5. Review, preservation, and reproducibility

The root mathematical audit checks the head formula's exceptional case,
the necessity of actual inward carries, the startup branches, the
shell-divisibility proof, and the explicit higher-modulus and outer-window
counterexamples. Its separate script reconstructs 8480 small startup
states, four large startup families, 48 higher-modulus pairs, 32
equal-window/equal-residue pairs, and both complete 240-map temporal
counterexamples. It also checks the new shell congruence on all seven
actual stationary words in the frozen census. It does not rerun the
entire exploratory selection.

The guarded-rule reviewer is a different researcher from both its
formula author and implementation author. That reviewer also authored
the higher-modulus package; the root supplies its separate mathematical
audit and literal counterexample reconstructions. These review roles
and their limits are explicit, rather than claiming wholly disjoint
authorship of every component.

Six new guarded-dynamics tests pass. Earlier suites are not rerun.
Integration preserves the preceding checkpoint's 2398 direct
non-overview bindings, binds the new source and report hashes, and
checks repository text, local links, and Python/JSON syntax. Only the
two overview documents change among inherited files.

```sh
python3 -B -m unittest tests.test_guarded_radial_dynamics -v
python3 -B scripts/review_guarded_radial_dynamics.py
python3 -B scripts/verify_odd_kernel_head_provenance.py
python3 -B scripts/verify_odd_center_return_higher_modulus_obstructions.py
python3 -B scripts/explore_valthree_prefix_dynamics.py --review-only
python3 -B scripts/review_odd_exterior_continuation.py
python3 -B scripts/check_odd_exterior_provenance_continuation.py
```

The next mathematical target is an actual carry history at the permitted
first-entry times. The guarded recurrence can propagate resolved regions;
neutral runs require extra state tied to the evolving center, not arbitrary
independent carry choices. No phase-sensitive all-base obstruction has yet
been proved. The broader Lychrel exploration goal remains active.
