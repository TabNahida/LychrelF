# Longer core returns as finite folded carry graphs

This note extends the [two-map core automaton](core-return-automaton.md)
to any fixed even number of core maps. A core map represents two ordinary
reverse-and-add operations. The target equation is

$$
F^{2r}(W)=E^r(W),\qquad E(W)=(b-1)W0,\qquad r\ge1,          \tag{1}
$$

with the core width increased by one at each application of F. Every
intermediate central value and image must fit its specified width.
The implementation is `scripts/long_core_return_automaton.py`.

The later [endpoint graph reduction](core-endpoint-graph-reduction.md)
completes the previously resource-limited radius-three cases in bases
14, 20, 24, and 36, proving no twelve-step return at any core width.
The bounded radius-three experiments below remain as historical records.

## 1. Padding commutes with the partial core map

Let W have width ell, value w, and fixed-width reverse v. Put

$$
z=w+bv+b-1-b^\ell,\qquad f=z+1+R_{\ell+1}(z).
$$

For every legal w, the upper bound on z is automatic:

$$
z\le (b^\ell-1)+b(b^\ell-1)+b-1-b^\ell=b^{\ell+1}-2.
$$

Thus validity of F requires z>=0 and f<b^(ell+1). For the padded core
E(W), direct substitution gives

$$
z_E=bz+b-1.                                                \tag{2}
$$

Its sign is nonnegative exactly when z>=0, including z=-1 as the strict
failure boundary. When z>=0, its width-(ell+3) word is `0 Z (b-1)`,
where Z is z at width ell+1. Reversing that word gives

$$
R_{\ell+3}(z_E)=(b-1)b^{\ell+2}+bR_{\ell+1}(z).
$$

Consequently

$$
F(E(W))=(b-1)b^{\ell+2}+bf=E(F(W)).                        \tag{3}
$$

The right side fits width ell+3 exactly when f<b^(ell+1). Therefore
F(E(W)) is defined if and only if F(W) is defined, and (3) holds on
that identical domain. Induction extends this equivalence to E^s for
every s>=0. Padding cannot conceal a failed core-map step.

## 2. Every normalized cycle has this form

Normalization removes any available pair consisting of a leading maximum
digit and a trailing zero. Let a normalized cycle use m applications of F
and remove a total of g pairs. Each application adds one to the width;
each removal subtracts two. Returning to the same width forces

$$
m=2g.                                                     \tag{4}
$$

Commutation (3), including its domain equivalence, moves every removed
pair to the end of the calculation. The unnormalized path therefore has
F^m(W)=E^g(W). Conversely, for a normalized starting W, (1), if defined
throughout, normalizes to a return of the same core after 2r maps,
possibly after passing through the same normalized core earlier. For a
padded starting W the same statement applies to its normalized core.
Its least period may be smaller than 2r. Thus (1) does not require a
primitive period.

The shell parameter increases by r, and the ordinary reverse-and-add
period is 4r. In particular, the next case after the previous four-step
architecture is eight reverse-and-add steps, not six. A symbolic prefix
can be handled separately once it enters a normalized cycle.

## 3. A finite state for any fixed number of layers

Write m=2r, let X^j be the core after j maps, with width L+j,
and let Z^j be its intermediate central word, of width L+j+1.
Layer j has carry sequences c^j for forming Z^j and d^j for
forming X^(j+1), for 0<=j<m. Its column equations are those of
the two-map automaton with the row index changed.

Before inward stage i>=1 the state retains:

* H_j=X^j_(L+j-i) for 1<=j<m: the last processed high digit
  of each intermediate core;
* c^j_i, c^j_(L+j+1-i), d^j_i, d^j_(L+j+1-i) for every layer;
* the last r low input digits X^0, in the order they were processed;
* the last r-1 high input digits X^0, also in processing order;
* the warm-up depth min(i,r).

The high input digits are delayed by one column relative to the low input.
Initialization has processed low X^0_0 and the two outermost columns of
every Z and output row, but no high input digit. A transition chooses
x=X^0_i and y=X^0_(L-i). Put h_0=y and h_j=H_j for j>=1.
Starting with a_0=x, solve each layer in order:

$$
\begin{aligned}
z_l&=a_j+h_j+c_l-bc'_l,&
z_h&=a_j+h_j+c'_h-bc_h,\\
a_{j+1}&=z_l+z_h+d_l-bd'_l,&
H'_{j+1}&=z_l+z_h+d'_h-bd_h.                                \tag{5}
\end{aligned}
$$

All displayed quantities must be digits and every carry must be binary.
For each choice of c'_h,d'_h, division with remainder determines the two
new low carries. The final high output H'_m is a target condition rather
than a stored digit. The first m-1 high outputs replace the H_j.

For i<r the final low and high outputs must be 0 and b-1. For i>=r
they must equal the input low and high digits at depth i-r. The queues
supply these digits. For r=1 the high target is the newly chosen y itself,
exactly as in the original two-layer automaton.

The initialization follows the exceptional outer column equations layer
by layer, starting with a choice of X^0_0. Each layer chooses its two
inward high carries; its low carries are fixed by ordinary addition.
The last output must have low digit zero and high digit b-1. All choices
and digit bounds are retained. Initial high input digits are not guessed
prematurely.

After warm-up there are m-1+r+(r-1)=4r-2 digit fields and 4m=8r
binary fields. Their finite ranges, together with the bounded depth flag
and shorter initial queues, give a finite state space independent of L.
Exhausting the reachable graph is therefore an all-width decision. A
resource-limited graph is explicitly inconclusive if it has no witness.

## 4. The finite central triangle

The increasing row widths leave a small triangle when the input fronts
meet. Its dimensions depend on m, never on L. Acceptance must complete
this triangle; repeating a graph state alone does not complete a core.

### 4.1. Odd input width

Let L=2i-1. The state before stage i has processed all input digits and
all of Z^0 and X^1. Their carries must meet: c_l^0=c_h^0 and
d_l^0=d_h^0. The unprocessed middle of X^j has j-1 digits, and
the unprocessed middle of Z^j has j digits.

Start with an empty middle in X^1. For j=1,...,m-1, let v be the
current middle value at width j-1 and append the stored H_j on its
high side: v*=v+H_j*b^(j-1). The shifted reflection in the first
map equation pairs this width-j word with its own reverse. Compute

$$
z_*=v_*+R_j(v_*)+c_l^j-b^j c_h^j,\qquad
v'=z_*+R_j(z_*)+d_l^j-b^j d_h^j.                           \tag{6}
$$

Both must fit width j. The second becomes the middle of X^(j+1).
At the end the middle has m-1=2r-1 digits. Its required digits,
least significant first, are the low queue in processing order followed
by the reversed high queue. This is precisely the slice of X^0 shifted
by r places in E^r(X^0).

### 4.2. Even input width

Let L=2i. At the i-th transition the two chosen input digits refer to
the same position, so require x=y. The layer-zero carry fronts cross:

$$
c'_l=c_h,\quad c'_h=c_l,\quad
d'_l=d_h,\quad d'_h=d_l.                                  \tag{7}
$$

These constraints also identify the two copies of its central Z and
output digits. In layer one the new carry fronts simply meet, so require
c'_l=c'_h and d'_l=d'_h there. The middle of X^2 is empty.

For j=2,...,m-1, repeat (6) with middle widths j-2 and j-1 instead
of j-1 and j. The final target has m-2 digits. For r>=2 it consists
of the entire new low queue followed by the reversed new high queue with
its newest element removed: that digit is the duplicated center. For
r=1 the target middle is empty. These are properties of a specific edge,
as in the earlier even-center test.

### 4.3. Short inputs and completeness

Queue-based acceptance starts only after i>=r. It covers all odd widths
L>=2r-1 and all even widths L>=2r. The finitely many smaller inputs,
including the empty core, are covered separately. The initial version
checked each directly. The current implementation first applies the
proved [all-period modular filter](core-period-congruences.md), then
evaluates every remaining value directly. Its output separates excluded
and evaluated counts. There is therefore no unexamined short-width
exception; historical saved graphs retain their original direct counts.

Given a valid arithmetic return, its unique carries produce an initial
state, inward edges, and exactly these center identifications. Conversely,
an accepting path plus its finite central triangle supplies every digit
and carry in every layer without a missing or inconsistent duplicated
column. Summing the column identities proves all intermediate equations
and bounds, and the target queues and center enforce E^r(X^0). These
two directions prove the automaton criterion.

## 5. Validation and experiments

For r=1, reachable-state counts, edge counts, accepted witness counts,
and minimum widths agree with the original independently reviewed
two-core-map automaton in every base 2--36. The general state is simply a
different arrangement of the same two digit fields and eight carries.
For r=2, all six selected graphs are complete:

| Base | States | Edges | Eight-step core return | Minimum core width |
| --- | ---: | ---: | --- | ---: |
| 2 | 2,836 | 3,195 | Exists | 2 |
| 14 | 4,975 | 5,886 | None at any width | -- |
| 20 | 1,110 | 1,844 | None at any width | -- |
| 24 | 1,324 | 2,208 | None at any width | -- |
| 26 | 34,626 | 37,255 | Exists | 3 |
| 36 | 1,982 | 3,316 | None at any width | -- |

The [full graph artifact](../results/long_core_return_automata_radius2.json)
uses compact JSON to retain every state and edge without redundant
indentation. Reproduce it with:

```bash
python3 scripts/long_core_return_automaton.py \
  --bases 2 14 20 24 26 36 --radius 2 \
  --max-seconds 180 --max-states 200000 \
  --output results/long_core_return_automata_radius2.json
python3 scripts/validate_long_core_returns.py
```

The independent checker imports neither graph generator. It solves
transitions from the last layer backward, whereas the generator works
forward from the input digits. For known output low digit a' and a
choice of new d_l,d_h, it recovers

$$
S=z_l+z_h=a'-d_l+b d'_l,\qquad
H'=S+d'_h-bd_h.
$$

Then a choice of c'_l,c'_h gives the input pair sum

$$
a+h=\frac{S-c_l-c'_h+b(c'_l+c_h)}2.                         \tag{8}
$$

An integer quotient and the digit bounds recover the preceding layer's
low input. At layer zero the pair sum is split into its possible two
digits, with the queued target condition enforced. This independently
reconstructs every edge, not merely the saved positive witnesses.
The central triangle is separately replayed by digit-by-digit addition,
rather than the generator's integer block formulas.

The [validation record](../results/long_core_return_validation.json)
checks all 46,853 transition sets and center states, reconstructs complete
reachability, and directly checks all 23 recorded witnesses. It also
compares 2,755,608 independently evaluated cores at widths three and four
against accepted path counts. Focused tests extend binary parity checks
through width eight and exercise six-layer centers as well as failed
domains and resource-limited outcomes.

## 6. No new period-eight core language in the selected bases

Checking the representative witnesses alone cannot exclude additional
period-eight families on longer paths. Instead compare the complete
r=2 folded language with the earlier r=1 language. Start one product
state for each r=2 initial state, paired with the set of all r=1
initial states having the same initial low input digit. At every edge,
advance that set through exactly the edges with the same low/high input
labels. This subset construction retains every possible r=1 carry path.

If an r=2 odd center accepts, require at least one accepting odd center
in the subset. If an r=2 even edge accepts, require at least one accepting
even edge among the matching r=1 edges. A violation would produce a
specific word in the language difference. Exhausting the reachable
product with no violation proves inclusion at every width. Widths below
three are separately compared by exact integer arithmetic.

The products exhaust 2,948 states in base two and 34,626 in base 26,
with no language difference. The reverse inclusion follows algebraically:
F^2(W)=E(W) and (3) imply F^4(W)=E^2(W). Therefore the two accepted
core languages are exactly equal in both bases. For bases 14, 20, 24,
and 36 both languages are empty. In all six selected bases, allowing
eight ordinary reverse-and-add steps adds no returning core beyond the
four-step equation. This is an all-width statement, not an observation
from the 23 shortest-path representatives.

## 7. Twelve-step follow-up and its resource boundary

For r=3 the state space grows substantially. The following first runs
used a 100,000-discovered-state threshold and a 30-second graph expansion
budget per base. Limits are checked between complete state expansions;
a final expansion can take the discovered-state count above the threshold.
The finite short-core checks are performed separately.

| Base | States discovered | States expanded | Stop reason | Short cores checked |
| --- | ---: | ---: | --- | ---: |
| 14 | 100,016 | 2,406 | State limit | 41,371 |
| 20 | 87,346 | 36,181 | Time limit | 168,421 |
| 24 | 100,084 | 2,732 | State limit | 346,201 |
| 36 | 101,864 | 1,456 | State limit | 1,727,605 |

No witness was found in these bounded runs. Every row remains unresolved;
none is an all-width exclusion. The short checks cover all widths zero
through four, exactly the inputs omitted by this radius's warm-up. All
discovered states, expanded edges, and the unexpanded frontier remain in
[the compressed graph archive](../results/long_core_return_automata_radius3_bounded.json.gz).
A [small summary](../results/long_core_return_automata_radius3_bounded.json)
records the limits and archive location. The compression is lossless.

```bash
python3 scripts/long_core_return_automaton.py \
  --bases 14 20 24 36 --radius 3 --max-seconds 30 --max-states 100000 \
  --output results/long_core_return_automata_radius3_bounded.json.gz
```

Wall-time limited frontiers can vary between runs. The saved frontier is
the evidence for the recorded counts. Before increasing raw search limits,
the next useful improvements are backward constraint propagation and a
smaller quotient of states that preserves the accepted language.

The decision concerns a fixed r and base. It does not exclude all return
periods when one such graph is negative, nor classify numerical Lychrel
behavior outside this partial core map. Positive complete shell families
still require compatible outer words and nonpalindrome witnesses.
